-- Prove2me | Theorems.hex_ac.hex_05.Thm_PositivityTheory_UnitarySelfGeneration_AlgOv_imageZ_blk
-- name    : PositivityTheory.UnitarySelfGeneration.AlgOv.imageZ_blk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:28:28.778748+00:00
-- url     : https://prove2.me/theorems/ac052e24-8b8a-5436-976c-cc6cc7e9365e
-- title:
--   Alg Ov: image Z blk
-- statement:
--   The Alg Ov construction uses the image Z blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/OAlgoverAlg.lean#L143-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/OAlgoverAlg.lean#L143-L156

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
variable {I : Type} [Fintype I] (k₀ : K) (ix : I ≃ ι k₀)

theorem PositivityTheory.UnitarySelfGeneration.AlgOv.imageZ_blk (y : (Σ k, ι k) → Ω) :
    imageZ (ι := fun _ : Unit => I) (blk k₀ ix) (mCoordIdeal y) =
      mCoordIdeal (ι := fun _ : Unit => I) (y ∘ blk k₀ ix) := by sorry
