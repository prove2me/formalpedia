-- Prove2me | Theorems.hex_88.hex_1f.Thm_UnitaryProducts_PaperProof_unified_products_walk
-- name    : UnitaryProducts.PaperProof.unified_products_walk
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:39:50.168362+00:00
-- url     : https://prove2.me/theorems/881f927d-2857-50d4-a872-b4a851b775d0
-- title:
--   Paper Proof: unified products walk
-- statement:
--   Theorem 4.6: apply the clock theorem and the direct logarithm jump
--   bound first, then substitute the logarithm's first and second derivative bounds.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UnifiedProducts.lean#L23-L156
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/PaperProof/UnifiedProducts.lean#L23-L156

module
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Definitions.hex_6a.hex_01.Def_UnitaryProducts_PaperProof_WalkCoefficients
public import Definitions.hex_5d.hex_ce.Def_UnitaryProducts_PaperProof_UnifiedProducts
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Real Set Filter MeasureTheory
open scoped Topology Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "K" => Icc (0 : ℝ) 1

theorem UnitaryProducts.PaperProof.unified_products_walk [NeZero d] {T : ℕ} (hT : 0 < T)
    (a : ℝ → ℝ) {w : ℝ} (hw : w < 2 * π) (W : ℝ → 𝕄)
    (ha : ContinuousOn a K) (hunit : (walk W 1).1)
    (harc : ∀ s ∈ K, ∀ z ∈ spectrum ℂ (W s),
      ∃ θ ∈ Icc (a s) (a s + w), z = Complex.exp (-I * (θ : ℂ)))
    (hc : ContDiffOn ℝ 2 W K) (H : ℝ → 𝕄)
    (hH : ∀ s ∈ K, (H s).IsHermitian)
    (hlog : ∀ s ∈ K, evol (H s) 1 = W s)
    (hwindow : ∀ s (hs : s ∈ K), ∀ i, (hH s hs).eigenvalues i ∈ Icc (a s) (a s + w))
    (U : ℝ → 𝕄) (hU : IsEvolution (fun t ↦ H (t / T)) U 0 T) :
    let Wd := derivWithin W K
    let Wdd := derivWithin Wd K
    let c₀ := frameBound w - frameBound (w / 2) / 2
    ‖evol (H 1) (1 / 2) * (walk W T).2 * evol (H 0) (-(1 / 2)) - U T‖ ≤
      (1 / T : ℝ) * (c₀ * walkLogSlope w * (‖Wd 0‖ + ‖Wd 1‖) +
        (1 / 24 + frameBound w) * walkLogSlope w * unitSupNorm Wdd +
          walk_square w * unitSupNorm Wd ^ 2) := by sorry
