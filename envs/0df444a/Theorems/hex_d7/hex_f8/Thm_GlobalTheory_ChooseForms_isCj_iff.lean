-- Prove2me | Theorems.hex_d7.hex_f8.Thm_GlobalTheory_ChooseForms_isCj_iff
-- name    : GlobalTheory.ChooseForms.isCj_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T05:48:05.851344+00:00
-- url     : https://prove2.me/theorems/d7f82db5-579b-461c-ba7a-3f777b31a145
-- title:
--   Choose Forms: is Cj iff
-- statement:
--   The Choose Forms construction uses the is Cj iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsElementsSelmerFormsSmallCorank.lean#L333-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsElementsSelmerFormsSmallCorank.lean#L333-L334

import Mathlib
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_d5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAlternatingFormLeftCorankLeOneStatement
import Definitions.hex_11.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemilinearCoefficientMapCocycles
import Definitions.hex_89.hex_8b.Def_Development_AutomorphicArithmetic_CyclotomicBounds_CyclotomicOrders_ExistsCycZPowNeOne
import Definitions.hex_05.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsElementsSelmerFormsSmallCorank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published GlobalTheory.ResSel
open GlobalTheory GlobalTheory.ChooseForms
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} (bkP : BKPh X)
  (i : X.Tw) (s : X.Sig i)
open GlobalTheory.TwistDet

theorem GlobalTheory.ChooseForms.isCj_iff {g g' : GE N} : IsCj X g g' ↔ g' = cConj X g := by sorry
