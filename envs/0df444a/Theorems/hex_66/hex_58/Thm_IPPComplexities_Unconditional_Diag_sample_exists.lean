-- Prove2me | Theorems.hex_66.hex_58.Thm_IPPComplexities_Unconditional_Diag_sample_exists
-- name    : IPPComplexities.Unconditional.Diag.sample_exists
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:46:58.391472+00:00
-- url     : https://prove2.me/theorems/6658f27b-1f9f-5441-99ff-c527fdbe61c4
-- title:
--   Finitely many samples estimate a family of events on the correct side of $1/2$
-- statement:
--   Let $\mu$ be a probability distribution on a finite set $A$, let $E$ be a finite family of events with $|E|\le 2^K$, where $K\ge 1$, given by indicator functions $f_e:A\to\{0,1\}$, and let $\mathrm{lower},\mathrm{upper}$ be predicates on $E$. Suppose that $\Pr_\mu[f_e=1]\ge 2/3$ whenever $\mathrm{lower}(e)$, and $\Pr_\mu[f_e=1]\le 1/3$ whenever $\mathrm{upper}(e)$. If $k\ge 256K$, then there is a sequence $T_1,\dots,T_k\in A$ such that for every $e\in E$,
--
--   $$
--   \mathrm{lower}(e)\Rightarrow \#\{j : f_e(T_j)=1\}\ge k/2, \qquad \mathrm{upper}(e)\Rightarrow \#\{j : f_e(T_j)=1\}<k/2.
--   $$
--
--   This is the Chernoff-and-union-bound step in which a randomized verifier is replaced by a short list of its sampled coin outcomes.
-- source:
--   Amit–Goldreich, On the Complexities of Interactive Proofs of Proximity, STOC 2027 submission #297, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/297.pdf, proof of Theorem 1.1 and Lemma 3.1 (pp. 7–9), derandomization of the verifier by sampling

import Definitions.hex_58.hex_da.Def_IPPComplexities_Unconditional_DiagLang
import Definitions.hex_21.hex_fc.Def_IPPComplexities_Unconditional_DiagCode

namespace IPPComplexities.Unconditional.Diag

/-- Chernoff + union bound: `k` i.i.d. samples from `μ` estimate all events of a family of
size `≤ 2^K` on the correct side of `1/2`. -/
theorem sample_exists {α E : Type} [Fintype α] [Fintype E] (μ : PMF α) (f : E → α → Bool)
    (lower upper : E → Prop) (K k : ℕ) (hK : 1 ≤ K) (hE : Fintype.card E ≤ 2 ^ K) (hk : 256 * K ≤ k)
    (hl : ∀ e, lower e → (2 : ℝ) / 3 ≤ ∑ a, (μ a).toReal * (if f e a then 1 else 0))
    (hu : ∀ e, upper e → ∑ a, (μ a).toReal * (if f e a then 1 else 0) ≤ 1 / 3) :
    ∃ T : Fin k → α, ∀ e,
      (lower e → k ≤ 2 * (Finset.univ.filter (fun j => f e (T j) = true)).card) ∧
      (upper e → 2 * (Finset.univ.filter (fun j => f e (T j) = true)).card < k) := by sorry

end IPPComplexities.Unconditional.Diag
