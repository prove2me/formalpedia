-- Prove2me | Theorems.hex_98.hex_2f.Thm_GlobalTheory_Nef_place_aeval_le_one
-- name    : GlobalTheory.Nef.place_aeval_le_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T01:02:11.66214+00:00
-- url     : https://prove2.me/theorems/982f6081-d3f8-4f4e-9637-dc629ebbbea7
-- title:
--   Nef: place aeval le one
-- statement:
--   The Nef construction uses the place aeval le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniquePlaceOrdEqOne.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniquePlaceOrdEqOne.lean#L17-L25

import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_91.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniquePlaceOrdEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped IntermediateField Polynomial RatFunc
open GlobalTheory.Nef
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Nef
open Polynomial
variable {k L : Type} [Field k] [Field L] [Algebra k L]

theorem GlobalTheory.Nef.place_aeval_le_one (x : L) (u : Place k L) (hx : u.1 x ≤ 1) (p : k[X]) :
    u.1 (aeval x p) ≤ 1 := by sorry
