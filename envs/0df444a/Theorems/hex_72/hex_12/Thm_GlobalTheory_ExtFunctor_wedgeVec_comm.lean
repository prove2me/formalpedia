-- Prove2me | Theorems.hex_72.hex_12.Thm_GlobalTheory_ExtFunctor_wedgeVec_comm
-- name    : GlobalTheory.ExtFunctor.wedgeVec_comm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:29:32.670925+00:00
-- url     : https://prove2.me/theorems/72128e08-c3e7-5bd7-a542-17d150c55329
-- title:
--   Ext Functor: wedge Vec comm
-- statement:
--   The Ext Functor construction uses the wedge Vec comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapComp.lean#L52-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapComp.lean#L52-L68

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExtFunctor
variable {m : ℕ}

theorem GlobalTheory.ExtFunctor.wedgeVec_comm (v v' : Fin m → ℂ) (w : Ext m) :
    wedgeVec v (wedgeVec v' w) = - wedgeVec v' (wedgeVec v w) := by sorry
