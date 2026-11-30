-- Prove2me | Theorems.hex_99.hex_ca.Thm_GlobalTheory_IsoTriv_PrimeIdempotent_mem_pow_of_map_dvd
-- name    : GlobalTheory.IsoTriv.PrimeIdempotent.mem_pow_of_map_dvd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:25:44.657617+00:00
-- url     : https://prove2.me/theorems/99ca87be-9221-5f26-84fc-f384c8084dcb
-- title:
--   Prime Idempotent: mem pow of map dvd
-- statement:
--   The Prime Idempotent construction uses the mem pow of map dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimeIdempotentApproximationsDVRProof.lean#L8-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimeIdempotentApproximationsDVRProof.lean#L8-L38

import Mathlib
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_9d.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeIdempotentApproximationsDVRProof
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IsoTriv
open GlobalTheory GlobalTheory.IsoTriv GlobalTheory.IsoTriv.PrimeIdempotent

theorem GlobalTheory.IsoTriv.PrimeIdempotent.mem_pow_of_map_dvd {R V : Type} [CommRing R] [IsDedekindDomain R] [CommRing V]
    [IsDomain V] [IsDiscreteValuationRing V] (φ : R →+* V) (b a : R) (hb : φ b ≠ 0) (n : ℕ)
    (hw : (Ideal.comap φ (IsLocalRing.maximalIdeal V)).IsMaximal)
    (hbn : b ∈ Ideal.comap φ (IsLocalRing.maximalIdeal V) ^ n) (z : V) (hz : φ a = φ b * z) :
    a ∈ Ideal.comap φ (IsLocalRing.maximalIdeal V) ^ n := by sorry
