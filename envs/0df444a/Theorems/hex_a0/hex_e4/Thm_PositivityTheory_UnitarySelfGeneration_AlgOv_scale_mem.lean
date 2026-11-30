-- Prove2me | Theorems.hex_a0.hex_e4.Thm_PositivityTheory_UnitarySelfGeneration_AlgOv_scale_mem
-- name    : PositivityTheory.UnitarySelfGeneration.AlgOv.scale_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:28:34.164902+00:00
-- url     : https://prove2.me/theorems/a0e47546-f541-5f72-b2d4-7dec528364c9
-- title:
--   Alg Ov: scale mem
-- statement:
--   The Alg Ov construction uses the scale mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/OAlgoverAlg.lean#L123-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/OAlgoverAlg.lean#L123-L136

import Definitions.hex_45.hex_ad.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ConjugateHermitianLineIsometries
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_b3.hex_04.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_OAlgoverAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ)
open scoped TensorProduct
open PositivityTheory PositivityTheory.UnitarySelfGeneration PositivityTheory.UnitarySelfGeneration.AlgOv
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]

theorem PositivityTheory.UnitarySelfGeneration.AlgOv.scale_mem {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ} (hP : IsMultiHomogIdeal (mCoordIdeal y))
    (hz : z ∈ mcPts (mCoordIdeal y)) {a : ℂ} (ha : a ≠ 0) : (fun p => a * z p) ∈ mcPts (mCoordIdeal y) := by sorry
