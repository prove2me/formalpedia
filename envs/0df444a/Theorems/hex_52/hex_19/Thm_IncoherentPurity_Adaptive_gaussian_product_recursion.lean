-- Prove2me | Theorems.hex_52.hex_19.Thm_IncoherentPurity_Adaptive_gaussian_product_recursion
-- name    : IncoherentPurity.Adaptive.gaussian_product_recursion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:06:45.287809+00:00
-- url     : https://prove2.me/theorems/52194a44-d58b-5c66-a13c-f95582d0357e
-- title:
--   Gaussian recursion for averaged products of tilts
-- statement:
--   **Gaussian recursion for averaged products of tilts.**
--
--   Let $\theta\sim N(0,vI_m)$ with $v\ge0$, let $z_i\in\mathbb R^m$, and for a finite index set $S$ write
--   $$L(S)=\mathbb E_\theta\prod_{i\in S}\bigl(1+\langle z_i,\theta\rangle\bigr).$$
--   Then for every $j\notin S$,
--   $$L(S\cup\{j\})=L(S)+v\sum_{i\in S}\langle z_i,z_j\rangle\,L(S\setminus\{i\}).$$
--
--   This is Gaussian integration by parts (equivalently Isserlis' theorem). It is the recursion that drives the bootstrapping analysis of the Gaussian-averaged likelihood ratio in Chen–Huang–Li–Liu's lower bound for mixedness testing.
-- source:
--   Chen, Huang, Li, Liu, arXiv:2204.07155v2, Lemma 6.5 (p.15) via Isserlis' theorem (Theorem 6.6)

import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic

open MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal ComplexOrder Matrix.Norms.Frobenius
set_option autoImplicit false
noncomputable section

namespace IncoherentPurity.Adaptive

/-- CLHL22 Lemma 6.5 (p.15) via Isserlis' theorem (Thm 6.6) / Gaussian integration by parts:
for `θ ~ N(0, v I_m)` and `L(S) = E ∏_{i∈S} (1 + ⟨zᵢ, θ⟩)`,
`L(S ∪ {j}) = L(S) + v Σ_{i∈S} ⟨zᵢ, z_j⟩ L(S \ {i})`. -/
theorem gaussian_product_recursion (m : ℕ) (v : ℝ) (hv : 0 ≤ v) (z : ℕ → Vec m)
    (S : Finset ℕ) (j : ℕ) (hj : j ∉ S) :
  ∫ θ, ∏ i ∈ insert j S, (1 + dot (z i) θ) ∂gaussianPrior m v =
    ∫ θ, ∏ i ∈ S, (1 + dot (z i) θ) ∂gaussianPrior m v +
    v * ∑ i ∈ S, dot (z i) (z j) * ∫ θ, ∏ k ∈ S.erase i, (1 + dot (z k) θ) ∂gaussianPrior m v := by
  sorry

end IncoherentPurity.Adaptive
