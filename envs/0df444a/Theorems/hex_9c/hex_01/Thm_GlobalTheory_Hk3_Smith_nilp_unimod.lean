-- Prove2me | Theorems.hex_9c.hex_01.Thm_GlobalTheory_Hk3_Smith_nilp_unimod
-- name    : GlobalTheory.Hk3.Smith.nilp_unimod
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:27:43.459921+00:00
-- url     : https://prove2.me/theorems/9c01cf30-cdf3-5fe4-b653-c1e4725b91c7
-- title:
--   Smith: nilp unimod
-- statement:
--   The Smith construction uses the nilp unimod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SmithNormalFormIntegralMatrix.lean#L93-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SmithNormalFormIntegralMatrix.lean#L93-L98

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

theorem GlobalTheory.Hk3.Smith.nilp_unimod {k : ℕ} (A : Matrix (Fin k) (Fin k) L) (hA : ∀ i j, A i j ∈ Formalism.UG.intL L)
    (hAA : A * A = 0) : IsUnimod (1 - A) := by sorry
