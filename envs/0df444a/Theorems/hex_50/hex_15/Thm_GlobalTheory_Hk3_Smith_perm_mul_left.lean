-- Prove2me | Theorems.hex_50.hex_15.Thm_GlobalTheory_Hk3_Smith_perm_mul_left
-- name    : GlobalTheory.Hk3.Smith.perm_mul_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:58:24.218835+00:00
-- url     : https://prove2.me/theorems/5015ba19-d666-5e71-841a-749787018de3
-- title:
--   Smith: perm mul left
-- statement:
--   The Smith construction uses the perm mul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SmithNormalFormIntegralMatrix.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SmithNormalFormIntegralMatrix.lean#L39-L41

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

theorem GlobalTheory.Hk3.Smith.perm_mul_left {k n : ℕ} (σ : Equiv.Perm (Fin k)) (x : Matrix (Fin k) (Fin n) L) :
    (1 : Matrix (Fin k) (Fin k) L).submatrix σ id * x = x.submatrix σ id := by sorry
