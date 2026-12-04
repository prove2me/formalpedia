-- Prove2me | Theorems.hex_a6.hex_36.Thm_GlobalTheory_CompanionTheory_Ar_Fl_Test_gram_inhabited
-- name    : GlobalTheory.CompanionTheory.Ar.Fl.Test.gram_inhabited
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:16:14.942932+00:00
-- url     : https://prove2.me/theorems/a6368ec6-a31b-5134-8233-c35531da550c
-- title:
--   Test: gram inhabited
-- statement:
--   The Test construction uses the gram inhabited property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LieMultIffExistsFrame.lean#L194-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/LieMultIffExistsFrame.lean#L194-L202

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

theorem GlobalTheory.CompanionTheory.Ar.Fl.Test.gram_inhabited : ∃ (P : Out.PolAV (Sp ℂ)) (v : Fin P.g → (epsAt (𝟙 (Sp ℂ)) ⟶ P.A))
    (Γ : Matrix (Fin P.g) (Fin P.g) ℂ), P.g = 1 ∧ (∀ i, IsTanAt P.A (𝟙 _) (v i)) ∧
      IsHodgeGram P.A P.L (𝟙 _) v Γ ∧ ∀ i, 0 < (Γ i i).re := by sorry
