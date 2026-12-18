-- Prove2me | Theorems.hex_9c.hex_5d.Thm_GlobalTheory_T_psiUnitOn_univ_of_pullback_generating
-- name    : GlobalTheory.T.psiUnitOn_univ_of_pullback_generating
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T00:49:44.45546+00:00
-- url     : https://prove2.me/theorems/9c5d0e8e-a828-5023-a8b7-9dc03844e7fa
-- title:
--   T: psi Unit On univ of pullback generating
-- statement:
--   The T construction uses the psi Unit On univ of pullback generating property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiUnitOnUnivOfPullbackGeneratingStatement.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PsiUnitOnUnivOfPullbackGeneratingStatement.lean#L16-L17

import Mathlib
import Definitions.hex_94.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiUnitOnUnivOfPullbackGenerating
import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_3f.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TraceFormTwistIsoOfPullback
import Definitions.hex_18.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QkIsPullFLeftIff
import Definitions.hex_65.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValEqOfAppInjective
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_35.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiUnitOnUnivOfPullbackGeneratingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.psiUnitOn_univ_of_pullback_generating : ∀ (R R' : Type) [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] (φ : R →+* R') (D : DegPre R) (D' : DegPre R'), IsPullDeg φ D D' → (∀ χ, PsiUnitOn D χ Set.univ) → ∀ x, PsiUnitOn D' x Set.univ := by sorry
