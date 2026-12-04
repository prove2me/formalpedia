-- Prove2me | Theorems.hex_77.hex_8e.Thm_GlobalTheory_Hk3_Smith_clear
-- name    : GlobalTheory.Hk3.Smith.clear
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:30:05.612466+00:00
-- url     : https://prove2.me/theorems/778eddf4-7e4d-5d2e-9512-04384668f891
-- title:
--   Smith: clear
-- statement:
--   The Smith construction uses the clear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SmithNormalFormIntegralMatrix.lean#L105-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SmithNormalFormIntegralMatrix.lean#L105-L150

import Mathlib
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntMat
import Definitions.hex_88.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SmithNormalFormIntegralMatrix
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk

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

theorem GlobalTheory.Hk3.Smith.clear {m n : ℕ} (x : Matrix (Fin (m+1)) (Fin (n+1)) L) (hp : x 0 0 ≠ 0)
    (hmax : ∀ i j, Valued.v (x i j) ≤ Valued.v (x 0 0)) :
    ∃ (R : Matrix (Fin (m+1)) (Fin (m+1)) L) (C : Matrix (Fin (n+1)) (Fin (n+1)) L), IsUnimod R ∧ IsUnimod C ∧
      R * x * C = blk (x 0 0) (Matrix.of fun i j => (R * x * C) i.succ j.succ) := by sorry
