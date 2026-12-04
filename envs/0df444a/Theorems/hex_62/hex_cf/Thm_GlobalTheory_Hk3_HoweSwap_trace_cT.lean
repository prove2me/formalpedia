-- Prove2me | Theorems.hex_62.hex_cf.Thm_GlobalTheory_Hk3_HoweSwap_trace_cT
-- name    : GlobalTheory.Hk3.HoweSwap.trace_cT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:30:11.180371+00:00
-- url     : https://prove2.me/theorems/62cfca36-676a-5c52-bd2c-ec231b2e635c
-- title:
--   Howe Swap: trace c T
-- statement:
--   The Howe Swap construction uses the trace c T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnramifiedLocalDualPairSwapHermitianAdjoint.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnramifiedLocalDualPairSwapHermitianAdjoint.lean#L45-L47

import Mathlib
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntMat
import Definitions.hex_68.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedLocalDualPairSwapHermitianAdjoint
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
open GlobalTheory GlobalTheory.Hk3 GlobalTheory.Hk3.HoweSwap
variable {L : Type} [Field L]

theorem GlobalTheory.Hk3.HoweSwap.trace_cT (σ : L →+* L) {a : ℕ} (A : Matrix (Fin a) (Fin a) L) :
    σ (Matrix.trace A) = Matrix.trace (Formalism.UG.cT σ A) := by sorry
