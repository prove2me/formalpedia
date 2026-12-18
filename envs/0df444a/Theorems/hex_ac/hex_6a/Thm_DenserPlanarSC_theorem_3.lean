-- Prove2me | Theorems.hex_ac.hex_6a.Thm_DenserPlanarSC_theorem_3
-- name    : DenserPlanarSC.theorem_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:15:06.689697+00:00
-- url     : https://prove2.me/theorems/ac6a57f2-76a2-58a5-be7c-61be5435ae9a
-- title:
--   Theorem 3 — classical absorption of $|CCZ\rangle$ corrections: correct, on-the-fly, off the critical path; controlled lookup via $2X$ entries
-- statement:
--   There are absolute constants $C,C'$ such that for every number $n=n_X$ of selection bits ($X=2^n$ entries) and every word length $w$ there is a classical update rule which, for each table, outcome pattern and node $p$, gives a list of word-XOR instructions for $p$, executed when $p$'s outcomes become available (nodes in injection order, starting from the skew data $s$), such that the instructions for $p$ depend only on the outcomes of nodes whose AND gate is performed no later than $p$'s, and for every table $\mathrm{data}$ and every pattern $\{(m_1[p],m_2[p])\}$ of measurement outcomes, with $s'$ the result:
--
--   1. the circuit with skew data $s'$ and **no feed-forward corrections** loads $\mathrm{data}[x]$ for every $x<2^n$ (errors propagating to descendants);
--   2. (on the fly) the instructions for $p$ write only entries not yet loaded when $p$'s AND gate is performed, there are at most $C\,|\mathrm{sub}(p)|$ of them, and at most $C'X\log_2X=C'\,2^nn$ in total;
--   3. in every schedule in which consecutive loads (in decreasing order) are at least $d_{LS}$ apart and the injection of $p$ precedes the loads of $\mathrm{sub}(p)$, if $0\le d_{\rm reaction}\le d_{LS}$, every entry written for $p$ is loaded at least $d_{\rm reaction}$ after $p$'s injection — the classical computation is never on the critical path and the reaction depth does not grow with $X$.
--
--   Moreover a controlled lookup of $X=2^n$ entries equals the uncontrolled lookup of the $2X$ entries $\mathrm{data}'[cX+x]=c\cdot\mathrm{data}[x]$, a skew tree over $n+1$ selection bits to which the first part applies (constant reaction depth is maintained).
--
--   Differences from the source:
--   - reading: (C6) with the parent's correct control $a_{\mathrm{par}(p)}$ → the parent's physical control $\tilde a_{\mathrm{par}(p)}$ (errors propagate to descendants); reason: the proof of Lemma 3 ((C10)) and of Theorem 3 use the physical control
--   - reading: "the update can be computed on the fly ... in $O(|\mathrm{sub}(p)|)$ work"; total $O(X\log X)$ → a rule fixed before the outcomes, whose instruction list for $p$ depends only on outcomes of nodes injected no later than $p$, executed in injection order, each instruction one word XOR (reading the original or the current data), at most $C|\mathrm{sub}(p)|$ per node and $C'2^nn$ in total, with $C,C'$ chosen before $n$; reason: work is counted as word XORs; $O(\cdot)$ is one absolute constant per bound
--   - reading: "updates not-yet-loaded data entries" → every written entry $t<2^n$ is not larger than every node of $\mathrm{sub}(p)$, i.e. not loaded when $p$'s AND gate is performed; reason: loads are in decreasing order and $p$'s gate precedes the loads of $\mathrm{sub}(p)$
--   - reading: "Provided $d_{LS}\ge d_{\rm reaction}$, the classical computation is never on the critical path"; "constant reaction depth" → for all load times $L$ with $L(q+1)+d_{LS}\le L(q)$ and injection times $I$ with $I(p)\le L(d)$ for $d\in\mathrm{sub}(p)$: every entry written for $p$ has $L(t)\ge I(p)+d_{\rm reaction}$; reason: the timing model of p. 40 and of the proof (one load of at least $d_{LS}$ between the injection and any target); the controller's own computation time is not modelled, as in the paper
--   - reading: "A controlled lookup of $X$ entries can be reduced to an uncontrolled lookup of $2X$ entries" → equality of the controlled lookup and the $2X$-entry lookup with $\mathrm{data}'[cX+x]=c\cdot\mathrm{data}[x]$ on every basis state, $x<X=2^n$; constant reaction depth follows from the first part at $n+1$; reason: Remark 2, p. 77
--   - encoding: data words, $\oplus$, nodes as subsets → $\mathbb F_2^w$; natural numbers $<2^n$ with bitwise operations; reason: identical arithmetic
-- source:
--   Low, Huggins, Berry, Khattar, White, Rubin, Babbush, A Denser Planar Surface Code, arXiv:2605.30455v1, Theorem 3, p. 40; proof in Appendix C 1, pp. 75-77 (Remark 2, p. 77)

import Mathlib
import Definitions.hex_a3.hex_7b.Def_DenserPlanarSC_SkewTreeQROM

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace DenserPlanarSC

/-- **Theorem 3** (Classical absorption of CCZ corrections), arXiv:2605.30455v1, p. 40
(proof in Appendix C 1, pp. 75-77).

There are absolute constants `C, C'` such that for every number `n = n_X` of selection bits
(`X = 2^n` entries) and word length `w` there is a classical update rule `U` — for each table
`data`, outcome pattern `m` and node `p`, a list `U data m p` of word-XOR instructions executed when
`p`'s outcomes become available, in injection (pre-)order, starting from the skew data `s` — with:

* (on the fly) the instructions for `p` depend only on the outcomes of nodes whose AND gate is
  performed no later than `p`'s;

and for every `data` and every pattern `m` of measurement outcomes, with `s'` the result:

1. the circuit with skew data `s'` and no feed-forward corrections loads `data[x]` for every
   `x < 2^n` (errors propagating to descendants);
2. the instructions for `p` write only entries that are not yet loaded when `p`'s AND gate is
   performed, number at most `C·|sub(p)|`, and number at most `C'·X·log₂X = C'·2^n·n` in total;
3. in every schedule where consecutive loads (decreasing order) are at least `d_LS` apart, the
   injection of `p` precedes the load of every node of `sub(p)`, and `p`'s outcomes are available
   `d_reaction` after its injection, with `0 ≤ d_reaction ≤ d_LS`: every entry written by `p`'s
   update is loaded at least `d_reaction` after `p`'s injection (no load waits for the classical
   controller, so the reaction depth does not grow with `X`);

and (Remark 2) a controlled lookup of `X = 2^n` entries is the uncontrolled lookup of the `2X`
entries `data'[c·X + x] = c·data[x]` (a skew tree over `n + 1` selection bits, to which the first
conjunct applies). -/
theorem theorem_3 :
    (∃ C C' : ℕ, ∀ n w : ℕ,
      ∃ U : (ℕ → Word w) → (ℕ → Bool × Bool) → ℕ → List XorInstr,
        (∀ (data : ℕ → Word w) (m m' : ℕ → Bool × Bool) (p : ℕ),
          (∀ q, InjectedNoLater n q p → m q = m' q) → U data m p = U data m' p) ∧
        ∀ (data : ℕ → Word w) (m : ℕ → Bool × Bool),
          (∀ x < 2 ^ n, qromOutput n m (runUpdates n (skewData data) (U data m)) x = data x) ∧
          (∀ p, ∀ ins ∈ U data m p,
            ins.1 < 2 ^ n ∧ ins.2.1 < 2 ^ n ∧ ¬ LoadedBeforeInjection n p ins.1) ∧
          (∀ p, (U data m p).length ≤ C * (subNodes n p).card) ∧
          (∑ p ∈ Finset.range (2 ^ n), (U data m p).length ≤ C' * (2 ^ n * n)) ∧
          (∀ dLS dReact : ℝ, 0 ≤ dReact → dReact ≤ dLS →
            ∀ I L : ℕ → ℝ,
              (∀ q, q + 1 < 2 ^ n → L (q + 1) + dLS ≤ L q) →
              (∀ p < 2 ^ n, ∀ d ∈ subNodes n p, I p ≤ L d) →
              ∀ p < 2 ^ n, ∀ ins ∈ U data m p, I p + dReact ≤ L ins.1)) ∧
    (∀ (n w : ℕ) (data : ℕ → Word w) (c : Bool) (x : ℕ) (z : Word w), x < 2 ^ n →
      lookupMap (2 * 2 ^ n) (ctrlTable (2 ^ n) data) ((if c then 2 ^ n else 0) + x, z) =
        ((if c then 2 ^ n else 0) + x, (ctrlLookupMap (2 ^ n) data (c, x, z)).2.2)) := by sorry

end DenserPlanarSC
