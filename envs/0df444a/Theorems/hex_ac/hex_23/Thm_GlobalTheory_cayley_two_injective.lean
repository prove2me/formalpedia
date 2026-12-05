-- Prove2me | Theorems.hex_ac.hex_23.Thm_GlobalTheory_cayley_two_injective
-- name    : GlobalTheory.cayley_two_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:50:12.350915+00:00
-- url     : https://prove2.me/theorems/ac23f113-58d5-5d02-a519-310309e7c224
-- title:
--   Global Theory: cayley two injective
-- statement:
--   The Global Theory construction uses the cayley two injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfCayleyTwoIZpowEqOneForall.lean#L8-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfCayleyTwoIZpowEqOneForall.lean#L8-L20

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_9f.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfCayleyTwoIZpowEqOneForall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
open Formalism.BasicNotions.TH
open GlobalTheory

theorem GlobalTheory.cayley_two_injective :
    Function.Injective (fun x : ℝ => (1 + 2 * Complex.I * x) / (1 - 2 * Complex.I * x)) := by sorry
