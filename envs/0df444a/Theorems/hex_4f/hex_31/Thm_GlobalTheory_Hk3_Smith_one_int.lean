-- Prove2me | Theorems.hex_4f.hex_31.Thm_GlobalTheory_Hk3_Smith_one_int
-- name    : GlobalTheory.Hk3.Smith.one_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T13:34:29.370691+00:00
-- url     : https://prove2.me/theorems/4f31e658-1dd8-5897-8ae0-0c4540cf9d54
-- title:
--   Smith: one int
-- statement:
--   The Smith construction uses the one int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SmithNormalFormIntegralMatrix.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SmithNormalFormIntegralMatrix.lean#L24-L27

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

theorem GlobalTheory.Hk3.Smith.one_int {k : ℕ} : ∀ i j, (1 : Matrix (Fin k) (Fin k) L) i j ∈ Formalism.UG.intL L := by sorry
