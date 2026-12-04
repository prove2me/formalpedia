-- Prove2me | Theorems.hex_b1.hex_c5.Thm_GlobalTheory_FontaineIneq_one_place_admissible_of_gap_constant_le
-- name    : GlobalTheory.FontaineIneq.one_place_admissible_of_gap_constant_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:58:50.844813+00:00
-- url     : https://prove2.me/theorems/b1c56c6c-b8a4-5583-bfd8-22f60bf395dd
-- title:
--   Fontaine Ineq: one place admissible of gap constant le
-- statement:
--   The Fontaine Ineq construction uses the one place admissible of gap constant le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/OnePlaceAdmissibleOfGapConstantLe.lean#L10-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/OnePlaceAdmissibleOfGapConstantLe.lean#L10-L12

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5f.hex_fc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LiftingTheory
import Definitions.hex_1b.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineInequalityDcrisFiniteConcreteRings
import Definitions.hex_f9.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OnePlaceAdmissibleOfGapConstantLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.FontaineIneq

theorem GlobalTheory.FontaineIneq.one_place_admissible_of_gap_constant_le : ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW), Formalism.MainNotions.LiftingTheory.adm22 D HW F := by sorry
