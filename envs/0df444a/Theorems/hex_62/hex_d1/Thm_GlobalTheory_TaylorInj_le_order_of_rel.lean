-- Prove2me | Theorems.hex_62.hex_d1.Thm_GlobalTheory_TaylorInj_le_order_of_rel
-- name    : GlobalTheory.TaylorInj.le_order_of_rel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:34:37.275402+00:00
-- url     : https://prove2.me/theorems/62d1bc54-a870-53e8-8140-69faaeb6669b
-- title:
--   Taylor Inj: le order of rel
-- statement:
--   The Taylor Inj construction uses the le order of rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationTaylorPowerSeriesInjectiveLocalRing.lean#L61-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationTaylorPowerSeriesInjectiveLocalRing.lean#L61-L64

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_b8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorIsRingHomStatement
import Definitions.hex_1c.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationTaylorPowerSeriesInjectiveLocalRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.FormalOrigin MvPowerSeries
noncomputable section
open GlobalTheory GlobalTheory.TaylorInj
variable {σ S : Type} [CommRing S]

theorem GlobalTheory.TaylorInj.le_order_of_rel {e : ℕ} {F G : MvPowerSeries σ S} (h : Rel e F G) : (e : ℕ∞) ≤ F.order := by sorry
