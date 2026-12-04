-- Prove2me | Theorems.hex_da.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_Fl_Test_gram_exists
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.Test.gram_exists
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:17:58.859589+00:00
-- url     : https://prove2.me/theorems/da7f35d0-773d-56f5-ad19-d8b0322f3a7c
-- title:
--   Test: gram exists
-- statement:
--   The Test construction uses the gram exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LieMultIffExistsFrame.lean#L177-L192
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LieMultIffExistsFrame.lean#L177-L192

import Mathlib
import Definitions.hex_20.hex_72.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeGram
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemeGlueAffineCover
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_3f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsGrpObjPolarised
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_84.hex_ae.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieMultIffExistsFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Fl.Test
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem GlobalTheory.CompanionTheory.Ar.Fl.Test.gram_exists (hT : ThetaUnifAV) (P : Out.PolAV (Sp ℂ)) :
    ∃ (v : Fin P.g → (epsAt (𝟙 (Sp ℂ)) ⟶ P.A)) (Γ : Matrix (Fin P.g) (Fin P.g) ℂ),
      (∀ i, IsTanAt P.A (𝟙 _) (v i)) ∧ IsHodgeGram P.A P.L (𝟙 _) v Γ ∧ ∀ i, 0 < (Γ i i).re := by sorry
