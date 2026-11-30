-- Prove2me | Theorems.hex_67.hex_5b.Thm_GlobalTheory_SatakeInv_tinv_scalGL
-- name    : GlobalTheory.SatakeInv.tinv_scalGL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:45:07.741609+00:00
-- url     : https://prove2.me/theorems/675b3682-d556-5d51-ac36-a76033669391
-- title:
--   Satake Inv: tinv scal GL
-- statement:
--   The Satake Inv construction uses the tinv scal GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EsymmInvMulEsymmCard.lean#L42-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/EsymmInvMulEsymmCard.lean#L42-L45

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

theorem GlobalTheory.SatakeInv.tinv_scalGL (c : Kˣ) : tinv (scalGL c : GL (Fin r) K) = scalGL c⁻¹ := by sorry
