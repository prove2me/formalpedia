-- Prove2me | Theorems.hex_8d.hex_e0.Thm_GlobalTheory_TaylorInj_ker_le_span
-- name    : GlobalTheory.TaylorInj.ker_le_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:34:44.390405+00:00
-- url     : https://prove2.me/theorems/8de0355d-3c47-5f61-82b1-be0191b83287
-- title:
--   Taylor Inj: ker le span
-- statement:
--   The Taylor Inj construction uses the ker le span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationTaylorPowerSeriesInjectiveLocalRing.lean#L105-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DerivationTaylorPowerSeriesInjectiveLocalRing.lean#L105-L143

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntDerApply
import Definitions.hex_b8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TaylorIsRingHomStatement
import Definitions.hex_1c.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationTaylorPowerSeriesInjectiveLocalRing
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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

theorem GlobalTheory.TaylorInj.ker_le_span {R A : Type} [CommRing R] [IsLocalRing R] [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (inc : R →+* A) (ev : A →+* R) (hev : ∀ r, ev (inc r) = r) {n : ℕ}
    (z : Fin n → A) (hz : ∀ i, ev (z i) = 0)
    (hm : maximalIdeal A = (maximalIdeal R).map inc ⊔ Ideal.span (Set.range z)) :
    RingHom.ker ev ≤ Ideal.span (Set.range z) := by sorry
