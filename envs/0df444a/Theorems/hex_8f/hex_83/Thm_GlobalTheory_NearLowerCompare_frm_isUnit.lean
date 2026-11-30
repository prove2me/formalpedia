-- Prove2me | Theorems.hex_8f.hex_83.Thm_GlobalTheory_NearLowerCompare_frm_isUnit
-- name    : GlobalTheory.NearLowerCompare.frm_isUnit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T05:25:50.768308+00:00
-- url     : https://prove2.me/theorems/8f834315-a242-4039-9d80-52eb70347fb3
-- title:
--   Near Lower Compare: frm is Unit
-- statement:
--   The Near Lower Compare construction uses the frm is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NearTrivialPointwise.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NearTrivialPointwise.lean#L41-L47

import Mathlib
import Definitions.hex_db.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LamXEquivariant
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_38.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NearTrivialPointwise
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NearLowerCompare
open Formalism.MainNotions.S GlobalTheory.Count Formalism.HN
variable (I : AutInst)

theorem GlobalTheory.NearLowerCompare.frm_isUnit (x : I.GA) (w : InfinitePlace I.E) : IsUnit (frm I x w).det := by sorry
