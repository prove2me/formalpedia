-- Prove2me | Theorems.hex_c0.hex_2c.Thm_UnitaryProducts_Prose_band_pair_gap_display
-- name    : UnitaryProducts.Prose.band_pair_gap_display
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:29:45.380988+00:00
-- url     : https://prove2.me/theorems/c02c0ed1-0c03-5b93-b75c-450133e2b1b9
-- title:
--   Prose: band pair gap display
-- statement:
--   The display in the proof of the spectral comparison: for phases `θ < β < φ` of one turn with
--   `e^{-iθ}`
--   in the band and `e^{-iφ}` outside it,
--   `Γ(W) ≤ min_k |θ - φ + 2πk| ≤ min {φ - θ, 2π - (φ - θ)}`; the first inequality is
--   Definition 2.5(ii) (`circularGap_le_gb` in the normal form `angularDistance_eq_min`), the
--   second is `k = 0` and `k = 1`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/WalkBandTransfer.lean#L40-L52
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/WalkBandTransfer.lean#L40-L52

module
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Definitions.hex_76.hex_21.Def_UnitaryProducts_Spectral_TrackedBandGap
public import Definitions.hex_94.hex_4d.Def_UnitaryProducts_Prose_WalkBandTransfer
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ} [NeZero d]
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
omit [NeZero d]

theorem UnitaryProducts.Prose.band_pair_gap_display {U : 𝕄} {α β θ φ : ℝ} (hθ : θ ∈ Ioo α β)
    (hφ : φ ∈ Ioo β (α + 2 * π))
    (hθs : Complex.exp (-I * (θ : ℂ)) ∈ spectrum ℂ U)
    (hφs : Complex.exp (-I * (φ : ℂ)) ∈ spectrum ℂ U) :
    Paper.circularGap U α β ≤ sInf (Set.range (fun k : ℤ ↦ |θ - φ + 2 * π * k|)) ∧
      sInf (Set.range (fun k : ℤ ↦ |θ - φ + 2 * π * k|)) ≤ min (φ - θ) (2 * π - (φ - θ)) := by sorry
