-- Prove2me | Theorems.hex_bc.hex_a4.Thm_GlobalTheory_ExtOne_genProd_one
-- name    : GlobalTheory.ExtOne.genProd_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T10:51:22.730525+00:00
-- url     : https://prove2.me/theorems/bca4402c-6cbb-4467-a4d5-c77b838b33b0
-- title:
--   Ext One: gen Prod one
-- statement:
--   The Ext One construction uses the gen Prod one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapOne.lean#L34-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExtMapOne.lean#L34-L44

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_83.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapOne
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
open GlobalTheory GlobalTheory.ExtOne

theorem GlobalTheory.ExtOne.genProd_one {m : ℕ} (S : Finset (Fin m)) :
    genProd (1 : Matrix (Fin m) (Fin m) ℂ) S = Pi.single S 1 := by sorry
