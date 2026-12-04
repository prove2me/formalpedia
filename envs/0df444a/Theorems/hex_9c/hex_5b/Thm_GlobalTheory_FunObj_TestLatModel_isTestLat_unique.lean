-- Prove2me | Theorems.hex_9c.hex_5b.Thm_GlobalTheory_FunObj_TestLatModel_isTestLat_unique
-- name    : GlobalTheory.FunObj.TestLatModel.isTestLat_unique
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T05:51:02.552873+00:00
-- url     : https://prove2.me/theorems/9c5b1a87-d2c2-5fb5-b212-dbdbcdfa2d5b
-- title:
--   Test Lat Model: is Test Lat unique
-- statement:
--   The Test Lat Model construction uses the is Test Lat unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsTestLatUnique.lean#L104-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsTestLatUnique.lean#L104-L105

import Mathlib
import Definitions.hex_c3.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GridTestLatticeLargestSlopeBound
import Definitions.hex_3c.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteClPlusAndExistsCoords
import Definitions.hex_8b.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTestLatUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV Formalism.UG Formalism.IndefR
open GlobalTheory.ChiGrid GlobalTheory.TestLat GlobalTheory.CoefModel
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct ComplexOrder
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.TestLatModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GlobalTheory.ChiGrid.GridData L sc}

theorem GlobalTheory.FunObj.TestLatModel.isTestLat_unique {rp : ClassReps G} {n : ℕ} {e : Fin n ≃ TestIx G × VVIdx (LaP G)} {X X' M M'}
    (h : IsTestLat G rp n e X M) (h' : IsTestLat G rp n e X' M') : M = M' := by sorry
