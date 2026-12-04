-- Prove2me | Theorems.hex_59.hex_55.Thm_GlobalTheory_FunObj_exists_coords
-- name    : GlobalTheory.FunObj.exists_coords
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:27:40.487322+00:00
-- url     : https://prove2.me/theorems/5955766f-2645-54de-8f5a-20304d4b5445
-- title:
--   Fun Obj: exists coords
-- statement:
--   The Fun Obj construction uses the exists coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteClPlusAndExistsCoords.lean#L74-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteClPlusAndExistsCoords.lean#L74-L80

import Mathlib
import Definitions.hex_c3.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GridTestLatticeLargestSlopeBound
import Definitions.hex_3b.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NatCastSmulMemHatL
import Definitions.hex_58.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasureToRealEqMass
import Definitions.hex_3c.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteClPlusAndExistsCoords
import Theorems.hex_50.hex_f6.Thm_Formalism_DivisionValues_StepBAux_exists_coords

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Lev GlobalTheory.ChiGrid
open Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField
open scoped ComplexOrder
open GlobalTheory GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {T : Type} {L : LevCh D T} {sc : Consts} (G : GlobalTheory.ChiGrid.GridData L sc)

theorem GlobalTheory.FunObj.exists_coords (h : (L.ΛY 0).FG) :
    ∃ n, Nonempty (Fin n ≃ GlobalTheory.FunObj.TestIx G × VVIdx (GlobalTheory.FunObj.LaP G)) := by sorry
