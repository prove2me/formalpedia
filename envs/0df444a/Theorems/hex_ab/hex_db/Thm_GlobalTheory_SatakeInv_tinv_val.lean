-- Prove2me | Theorems.hex_ab.hex_db.Thm_GlobalTheory_SatakeInv_tinv_val
-- name    : GlobalTheory.SatakeInv.tinv_val
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:59:39.567268+00:00
-- url     : https://prove2.me/theorems/abdbb014-2128-5935-9612-0f0e2d911233
-- title:
--   Satake Inv: tinv val
-- statement:
--   The Satake Inv construction uses the tinv val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EsymmInvMulEsymmCard.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EsymmInvMulEsymmCard.lean#L19-L21

import Mathlib
import Definitions.hex_fb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RpowNegLeNormOfComponent
import Definitions.hex_51.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EsymmInvMulEsymmCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SatakeInv
open Matrix
variable {K : Type} [Field K] {r : ℕ}

theorem GlobalTheory.SatakeInv.tinv_val (g : GL (Fin r) K) :
    ((tinv g : GL (Fin r) K) : Matrix (Fin r) (Fin r) K) = ((g⁻¹ : GL (Fin r) K) : Matrix (Fin r) (Fin r) K)ᵀ := by sorry
