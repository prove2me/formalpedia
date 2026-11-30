-- Prove2me | Theorems.hex_64.hex_1a.Thm_PositivityTheory_UnitarySelfGeneration_AlgOv_multi_of_homog
-- name    : PositivityTheory.UnitarySelfGeneration.AlgOv.multi_of_homog
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:10:14.418633+00:00
-- url     : https://prove2.me/theorems/641ad2b2-8071-4c21-a02c-79ce52e66792
-- title:
--   Alg Ov: multi of homog
-- statement:
--   The Alg Ov construction uses the multi of homog property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/OAlgoverAlg.lean#L245-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HomogeneousNonvanishing/OAlgoverAlg.lean#L245-L252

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

theorem PositivityTheory.UnitarySelfGeneration.AlgOv.multi_of_homog {d : ℕ} {s : MRing (fun _ : Unit => I)} (h : s.IsHomogeneous d) :
    IsMultiHomog s (fun _ => d) := by sorry
