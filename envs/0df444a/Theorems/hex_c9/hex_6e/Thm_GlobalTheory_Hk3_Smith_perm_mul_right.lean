-- Prove2me | Theorems.hex_c9.hex_6e.Thm_GlobalTheory_Hk3_Smith_perm_mul_right
-- name    : GlobalTheory.Hk3.Smith.perm_mul_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:58:47.388677+00:00
-- url     : https://prove2.me/theorems/c96e6bb0-0fde-588a-8697-ac03763514ab
-- title:
--   Smith: perm mul right
-- statement:
--   The Smith construction uses the perm mul right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SmithNormalFormIntegralMatrix.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SmithNormalFormIntegralMatrix.lean#L43-L45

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

theorem GlobalTheory.Hk3.Smith.perm_mul_right {k n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Matrix (Fin k) (Fin n) L) :
    x * (1 : Matrix (Fin n) (Fin n) L).submatrix id σ = x.submatrix id σ := by sorry
