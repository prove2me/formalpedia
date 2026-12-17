-- Prove2me | Theorems.hex_cf.hex_25.Thm_TargetingNoTransfers_corollary_1
-- name    : TargetingNoTransfers.corollary_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T21:59:54.776474+00:00
-- url     : https://prove2.me/theorems/cf254493-47b5-578a-888f-8074b100d23a
-- title:
--   Corollary 1 — i.i.d. values with x f_M(x)/F_M(x) non-increasing make the pure option mechanism optimal
-- statement:
--   Let $F_M$ be a probability law on $[0,\bar v]$ ($\bar v>0$) with Lebesgue density $f_M$ positive on $(0,\bar v)$, such that $x f_M(x)/F_M(x)$ is non-increasing on $(0,\bar v)$ (5), where $F_M(x)=F_M((-\infty,x])$. Let the values $V_1,\dots,V_N$ be i.i.d. with law $F_M$, and let primitives with equal supplies $s_1=\dots=s_N$ satisfy the standing assumptions, with $G$ the law of $\Theta=V/\sum_jV_j$ and $\lambda$ a version of $E[\sum_jV_j\mid\Theta]$. Then the pure option mechanism is optimal.
--
--   Differences from the source:
--   - reading: supplies s > 0 → every coordinate s_i > 0 (s ≫ 0); reason: Definition 1 needs q ∈ R^N_{++} with all supplies binding; Proposition 3 and Lemma 12 state s ≫ 0 and footnote 7 treats zero coordinates separately
--   - encoding: g ∈ H¹(Γ) (Assumption 1) with boundary and interface integrals taken with the Sobolev trace of g (p. 44) → the weak gradient (P.grad, weak-derivative identity against smooth test functions compactly supported in Γ°) and the trace (P.tr, Green's identity of Theorem 5 on Γ and on every pure-option region Γ_i(q)) are carried as data; reason: Mathlib has no Sobolev spaces or traces; for g ∈ H¹ these objects exist and are unique a.e. (the quasi-continuous representative is the trace on every such face), so no instance is excluded
--   - encoding: points and allocations in R^N, goods 1,…,N, m and σ the (N−1)- and (N−2)-dimensional Lebesgue/Hausdorff measures → EuclideanSpace ℝ (Fin N), goods Fin N, m and σ the normalized Hausdorff measures (ω_d/2^d)·μH[d]; reason: Hausdorff measure needs the Euclidean metric; the normalization makes μH[d] the d-dimensional surface measure
--   - encoding: allocation rules x : Γ → R^N_+ (measurability implicit in the integrals of (S'), (O')) → components of x are G-integrable (which carries a.e.-strong measurability); integrals of (S') are componentwise Bochner integrals; reason: a non-integrable rule cannot satisfy (S') in the paper's sense; this rules out the Bochner junk value 0
--   - encoding: the pure option mechanism is optimal → PureIsOptimal P: a pure option mechanism exists and every pure option mechanism solves Problem 1; reason: by Fact 1 the mechanism exists and all tie-breakings are feasible with equal welfare, so this is the paper's phrase
-- source:
--   Tokarski, Targeting Without Transfers, arXiv:2602.00487v7, Corollary 1, p. 18

import Mathlib
import Definitions.hex_0e.hex_82.Def_TargetingNoTransfers_Conditions

open MeasureTheory

namespace TargetingNoTransfers

/-- **Corollary 1** (Tokarski, *Targeting Without Transfers*, arXiv:2602.00487v7, Corollary 1, pp. 18–19). Assume `s_1 = … = s_N` and that the
unnormalized values `V_1, …, V_N` are i.i.d. with distribution `F_M` supported on `[0, v̄]` with a
density `f_M` positive on `(0, v̄)`. If `x f_M(x)/F_M(x)` is non-increasing on `(0, v̄)` (5), the
pure option mechanism is optimal.

**Formalization Note.**
* `F = F_M^{⊗N}` on `ℝ^N` (product measure moved to Euclidean coordinates); the primitives
  are those of `F`: `G` is the law of `Θ = V/∑_j V_j` and `λ` a version of `E[∑_j V_j ∣ Θ]`;
  they also satisfy the standing assumptions (Assumption 1 is imposed "throughout").
* `F_M(x) = F_M((−∞, x])`; the density is with respect to Lebesgue measure.
-/
theorem corollary_1 {N : ℕ} (P : Primitives N) (hP : P.Standing) (FM : Measure ℝ) (vbar : ℝ)
    (fM : ℝ → ℝ) (hvbar : 0 < vbar) (hFM : IsProbabilityMeasure FM)
    (hsupp : FM (Set.Icc 0 vbar)ᶜ = 0)
    (hdens : FM = volume.withDensity (fun t => ENNReal.ofReal (fM t)))
    (hpos : ∀ t ∈ Set.Ioo 0 vbar, 0 < fM t)
    (hrhr : AntitoneOn (fun t => t * fM t / (FM (Set.Iic t)).toReal) (Set.Ioo 0 vbar))
    (hG : P.G = ((Measure.pi (fun _ : Fin N => FM)).map (WithLp.toLp 2)).map normalize)
    (hlam : IsWeightOf ((Measure.pi (fun _ : Fin N => FM)).map (WithLp.toLp 2)) P.lam)
    (hs : ∀ i j, P.s i = P.s j) :
    PureIsOptimal P := by sorry

end TargetingNoTransfers
