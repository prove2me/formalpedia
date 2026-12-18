-- Prove2me | Theorems.hex_7f.hex_71.Thm_DenserPlanarSC_Faithfulness_theorem_3
-- name    : DenserPlanarSC.Faithfulness.theorem_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-14T22:14:56.518379+00:00
-- url     : https://prove2.me/theorems/7f71ebf6-4599-5c12-98b1-3fcccbf0f149
-- title:
--   Theorem 3 (all clauses), controller-cost model — one online program absorbs all $|CCZ\rangle$ corrections in $O(|\mathrm{sub}(p)|)$ charged work, writes $t<p$, ready before every load
-- statement:
--   There are absolute constants $C,C'\in\mathbb N$ and one controller program $P$ (in the word-RAM controller model, the same for every $n$ and $w$) such that for every number $n$ of selection bits ($X=2^n$ entries), every word length $w$, every table $\mathrm{data}$ and every pattern $\{(m_1[p],m_2[p])\}$ of measurement outcomes, the online run of $P$ — events at the injection nodes ($\mathrm{par}(p)\ne0$) in injection order, event $p$ with step budget $C\,|\mathrm{sub}(p)|$, starting from $s'=s$ — satisfies:
--
--   - **(a)** every event $p$ stops after $W(p)\le C\,|\mathrm{sub}(p)|$ executed instructions, where every executed instruction (address arithmetic, comparisons, jumps, register and memory moves, data-word XORs) costs one unit;
--   - **(b)** the total work is $\sum_pW(p)\le C'\,X\log_2X=C'\,2^n n$;
--   - **(c)** every data-word write of event $p$ is to an entry $t<p$ (so $t\notin\mathrm{sub}(p)$, and $t$ is loaded after all of $\mathrm{sub}(p)$: the update is in place and timely);
--   - **(d)** with $s'$ the data after the last event, the circuit with skew data $s'$ and no feed-forward corrections loads $\mathrm{data}[x]$ for every $x<2^n$ (errors propagating to descendants);
--   - **(e)** (scheduling) for all reals $d_{LS},d_{\rm reaction},\tau$ with $d_{\rm reaction}\ge0$, $\tau\ge0$ and $d_{\rm reaction}+C\tau\le d_{LS}$, all load times $L$ with $L(q+1)+d_{LS}\le L(q)$ for $q+1<2^n$, injection times $I$ with $I(p)\le L(d)$ for $p<2^n$, $d\in\mathrm{sub}(p)$, and completion times $F$ with $F(p)\le I(p)+d_{\rm reaction}+\tau\,W(p)$ for every event $p$: every entry $t$ written by event $p$ satisfies $F(p)\le L(t)$ — the corrected word is ready before it is loaded.
--
--   With $\tau=0$ the hypothesis of (e) is the paper's $d_{LS}\ge d_{\rm reaction}$.
--
--   Second conjunct (the closing sentence, "Consequently … a controlled lookup of $X$ entries can be reduced to an uncontrolled lookup of $2X$ entries, maintaining constant reaction depth"; Remark 2, p. 77): for every $n$, $w$, table $\mathrm{data}$, control bit $c$, $x<2^n$ and output word $z$, the uncontrolled lookup of the $2\cdot2^n$-entry table $\mathrm{data}'[c\cdot2^n+x]=c\cdot\mathrm{data}[x]$ at address $c\cdot2^n+x$ maps $z$ to the same word as the controlled lookup of $\mathrm{data}$ on $|c\rangle|x\rangle|z\rangle$. Constant reaction depth for the controlled lookup is then the first conjunct at $n+1$ selection bits (the same conjunct as in the published base item `DenserPlanarSC.theorem_3`).
--
--   Differences from the source:
--   - reading: "the classical controller updates not-yet-loaded data entries in $O(|\mathrm{sub}(p)|)$ work"; total $O(X\log X)$ → one fixed program $P$ of an explicit word-RAM (address word $n+2$ bits, arithmetic modulo $2^{n+2}$, no multiplication, data words never read into address registers, whole-word XOR reading the original or the current data), run online at each injection event in injection order with only $p,m_1[p],m_2[p]$ as new input, every executed instruction charged one unit, $W(p)\le C|\mathrm{sub}(p)|$ and $\sum_pW(p)\le C'2^nn$ with $C,C',P$ chosen before $n,w,\mathrm{data},m$; reason: the paper names no machine model; this charges selection, addressing and execution alike, and $O(\cdot)$ is one absolute constant per bound
--   - reading: "there exists a classical update to the skew data $s\mapsto s'$" → $s'$ is the working copy after the controller's last event, started from $s'=s$; reason: the proof's construction (p. 76) computes $s'$ by the controller's in-place updates
--   - reading: "updates not-yet-loaded data entries" → every data-word write of event $p$ is to an entry $t<p$; reason: Lemma 3 (p. 76) proves every correction target satisfies $d'<p$, which is what makes the update in place and timely under decreasing-order loads
--   - reading: (C6) with the parent's correct control $a_{\mathrm{par}(p)}$ → the parent's physical control $\tilde a_{\mathrm{par}(p)}$ (errors propagate to descendants); reason: the proofs of Lemma 3 ((C10)) and Theorem 3 use the physical control; the published base definition `ctrlErr` is reused
--   - generalization: "Provided $d_{LS}\ge d_{\rm reaction}$, the classical computation is never on the critical path" → for all $L$, $I$, $F$ with decreasing loads $d_{LS}$ apart, injection before the loads of $\mathrm{sub}(p)$, and update completion $F(p)\le I(p)+d_{\rm reaction}+\tau W(p)$, under $d_{\rm reaction}+C\tau\le d_{LS}$: $F(p)\le L(t)$ for every entry $t$ written by event $p$; reason: the paper does not charge controller time; the update starting when outcomes arrive and running at $\tau$ per unit of work without backlog is the stated latency/throughput assumption, and $\tau=0$ gives the paper's $d_{LS}\ge d_{\rm reaction}$, so the Lean statement (every $\tau\ge0$) specializes to the paper's claim at $\tau=0$
--   - encoding: data words, $\oplus$, nodes as subsets → $\mathbb F_2^w$; natural numbers $<2^n$ with bitwise operations; $X\log X$ as $2^n n$; reason: identical arithmetic (base mission conventions)
-- source:
--   Low, Huggins, Berry, Khattar, White, Rubin, Babbush, A Denser Planar Surface Code, arXiv:2605.30455v1, Theorem 3, p. 40; proof in Appendix C 1, pp. 75-76 (Lemma 3, p. 76; Remark 1, p. 77)

import Mathlib
import Definitions.hex_a3.hex_7b.Def_DenserPlanarSC_SkewTreeQROM
import Definitions.hex_5f.hex_21.Def_DenserPlanarSC_Faithfulness_CtrlProgram
import Definitions.hex_c3.hex_f3.Def_DenserPlanarSC_Faithfulness_CtrlRun
import Definitions.hex_14.hex_d0.Def_DenserPlanarSC_Faithfulness_TimingModel

set_option autoImplicit false

noncomputable section

open scoped BigOperators

namespace DenserPlanarSC.Faithfulness

open DenserPlanarSC

/-- **Theorem 3** (Classical absorption of CCZ corrections), arXiv:2605.30455v1, p. 40 (proof in
Appendix C 1, pp. 75-77), in an explicit controller-cost model.

There are absolute constants `C, C'` and one controller program `P` (the same for every `n` and `w`)
such that for every number `n` of selection bits (`X = 2^n`), word length `w`, table `data` and
outcome pattern `m`, the online run of `P` (events at the injection nodes, in injection pre-order,
each event `p` with budget `C·|sub(p)|`, starting from `s′ = skewData data`) satisfies:
* (a) every event `p` stops within `C·|sub(p)|` executed instructions, every instruction (address
  arithmetic, comparisons, jumps, register and memory moves, data-word XORs) costing one unit;
* (b) the total work is at most `C'·X·log₂X = C'·2^n·n`;
* (c) every data-word write of event `p` is to an entry `t < p` (in place and timely);
* (d) the circuit with the resulting data `s′` and no feed-forward corrections loads `data[x]` for
  every `x < 2^n` (errors propagating to descendants);
* (e) (scheduling) for all `d_LS, d_reaction, τ` with `d_reaction ≥ 0`, `τ ≥ 0` and
  `d_reaction + C·τ ≤ d_LS`, all load times `L` (decreasing, `d_LS` apart), injection times `I`
  (before the loads of `sub(p)`) and completion times `F` with `F p ≤ I p + d_reaction + τ·W(p)`:
  every entry `t` written by event `p` is ready before its load, `F p ≤ L t`.

Second conjunct ("Consequently … a controlled lookup of `X` entries can be reduced to an
uncontrolled lookup of `2X` entries", p. 40; Remark 2, p. 77): on every basis state `|c⟩|x⟩|z⟩`
with `x < 2^n`, the uncontrolled lookup of the `2·2^n`-entry table `data'[c·2^n + x] = c·data[x]`
at address `c·2^n + x` acts on the output register as the controlled lookup of `data`. Constant
reaction depth for it is the first conjunct at `n + 1` selection bits. -/
theorem theorem_3 :
    (∃ C C' : ℕ, ∃ P : CtrlProg, ∀ (n w : ℕ) (data : ℕ → Word w) (m : ℕ → Bool × Bool),
      let R := ctrlRun n P data m (fun p => C * (subNodes n p).card)
      (∀ p ∈ events n, R.halted p = true ∧ R.work p ≤ C * (subNodes n p).card) ∧
      ((events n).map R.work).sum ≤ C' * (2 ^ n * n) ∧
      (∀ p ∈ events n, ∀ t ∈ R.writes p, t < p) ∧
      (∀ x < 2 ^ n, qromOutput n m R.final.dat x = data x) ∧
      (∀ dLS dReact τ : ℝ, 0 ≤ dReact → 0 ≤ τ → dReact + (C : ℝ) * τ ≤ dLS →
        ∀ L I F : ℕ → ℝ, LoadsSpaced n dLS L → InjectedBeforeSubtree n I L →
          UpdateLatency n dReact τ R.work I F →
          ∀ p ∈ events n, ∀ t ∈ R.writes p, F p ≤ L t)) ∧
    (∀ (n w : ℕ) (data : ℕ → Word w) (c : Bool) (x : ℕ) (z : Word w), x < 2 ^ n →
      lookupMap (2 * 2 ^ n) (ctrlTable (2 ^ n) data) ((if c then 2 ^ n else 0) + x, z) =
        ((if c then 2 ^ n else 0) + x, (ctrlLookupMap (2 ^ n) data (c, x, z)).2.2)) := by sorry

end DenserPlanarSC.Faithfulness
