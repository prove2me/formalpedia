-- Prove2me | Theorems.hex_6f.hex_36.Thm_SellSuppInfo_lemma_1
-- name    : SellSuppInfo.lemma_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:30:00.810356+00:00
-- url     : https://prove2.me/theorems/6f360789-1ab2-5ce9-af1e-fe863382b3bc
-- title:
--   Lemma 1 — the min–max value of (10) is attained
-- statement:
--   Let $\mathcal T$ be a finite type space and $\pi\in\mathcal T$. The minimum in (10) is attained: there is a signal $\tilde\pi$ with $U(\tilde\pi\vee\pi)=\bar U$ such that $\max_{\pi'\in\mathcal T}V(\tilde\pi\mid\pi')=\underline V(\pi)$, and every signal $\tilde\pi'$ with $U(\tilde\pi'\vee\pi)=\bar U$ has $\max_{\pi'\in\mathcal T}V(\tilde\pi'\mid\pi')\ge\underline V(\pi)$.
--
--   Differences from the source:
--   - encoding: signals as finite partitions of Ω × [0,1] into (Lebesgue) measurable messages; U(π) = Σ µ(s) u(s) with posteriors µ(ω|s) → Signal: Finset of nonempty sets with Borel-measurable sections partitioning Ω × unitInterval; U(π) = Σ_s max_a Σ_ω µ0(ω) µ(s|ω) u(a,ω), the join value (7) summed over all pairs; reason: Lean convention; µ(s)·u(s) equals the unnormalized max for µ(s) > 0, null messages and null intersections contribute 0 as in (4) and (7); a Lebesgue-measurable message agrees with a Borel one up to a null set and every value depends on messages only through the measures of their sections, so restricting to Borel messages changes no value; same instances
--   - reading: V̲(π) is well defined → IsLeast (minmaxValues D T π) (Vlow D T π): the min in (10) is attained; reason: well-definedness of a min is its attainment; the proof (pp. 32–33) shows a minimizer exists
-- source:
--   Skënderaj, Selling Supplemental Information, arXiv:2511.14103v3, Lemma 1, p. 15

import Mathlib
import Definitions.hex_58.hex_83.Def_SellSuppInfo_Model
import Definitions.hex_b7.hex_40.Def_SellSuppInfo_Screening

namespace SellSuppInfo

/-- **Lemma 1** (Skënderaj, Selling Supplemental Information, arXiv:2511.14103v3, Lemma 1,
p. 15). For every finite type space `T` and every type `π ∈ T`, the min–max problem (10)
defining `V̲(π)` has a minimizer: the value `V̲(π)` is the least element of the set of values
`max_{π'∈T} V(π̃ | π')` over the signals `π̃` with `U(π̃ ∨ π) = Ū`.

**Formalization Note.** "`V̲(π)` is well defined" is the attainment of the `min` in (10)
(proof, pp. 32–33): `IsLeast` asserts that some feasible `π̃` attains the value and that no
feasible signal does better. `T` is a finite `Set (Signal Ω)` containing `π`. -/
theorem lemma_1 {Ω A : Type*} [Fintype Ω] [Fintype A] (D : DecisionProblem Ω A)
    (T : Set (Signal Ω)) (hT : T.Finite) (π : Signal Ω) (hπ : π ∈ T) :
    IsLeast (minmaxValues D T π) (Vlow D T π) := by sorry

end SellSuppInfo
