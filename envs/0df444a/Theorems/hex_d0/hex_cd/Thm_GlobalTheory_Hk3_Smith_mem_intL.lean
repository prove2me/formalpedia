-- Prove2me | Theorems.hex_d0.hex_cd.Thm_GlobalTheory_Hk3_Smith_mem_intL
-- name    : GlobalTheory.Hk3.Smith.mem_intL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T13:36:53.488784+00:00
-- url     : https://prove2.me/theorems/d0cddf58-7e91-5279-bad7-25cfb194f204
-- title:
--   Smith: mem int L
-- statement:
--   The Smith construction uses the mem int L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SmithNormalFormIntegralMatrix.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SmithNormalFormIntegralMatrix.lean#L12-L13

import Mathlib
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntMat
import Definitions.hex_88.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmithNormalFormIntegralMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.Smith
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.Hk3.Smith.mem_intL {a : L} : a ∈ Formalism.UG.intL L ↔ Valued.v a ≤ 1 := by sorry
