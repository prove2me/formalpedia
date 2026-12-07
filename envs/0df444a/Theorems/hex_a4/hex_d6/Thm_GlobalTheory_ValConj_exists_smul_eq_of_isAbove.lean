-- Prove2me | Theorems.hex_a4.hex_d6.Thm_GlobalTheory_ValConj_exists_smul_eq_of_isAbove
-- name    : GlobalTheory.ValConj.exists_smul_eq_of_isAbove
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:21:48.762069+00:00
-- url     : https://prove2.me/theorems/a4d66b9f-bbc6-569d-8a1c-d55e912493f7
-- title:
--   Val Conj: exists smul eq of is Above
-- statement:
--   The Val Conj construction uses the exists smul eq of is Above property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGaloisSmulEqValuationSubringOverDvr.lean#L19-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGaloisSmulEqValuationSubringOverDvr.lean#L19-L49

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_d0.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTransitiveOnValuationRingsStatement
import Definitions.hex_fe.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisSmulEqValuationSubringOverDvr
import Theorems.hex_8f.hex_bb.Thm_GlobalTheory_ProlongConj_exists_smul_eq_of_isAbove

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Pointwise
open GlobalTheory.Published GlobalTheory.Published.AbVarRed
open GlobalTheory GlobalTheory.ValConj

theorem GlobalTheory.ValConj.exists_smul_eq_of_isAbove (R K : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field K]
    [Algebra R K] [IsFractionRing R K] (Ω : Type) [Field Ω] [Algebra K Ω] [IsGalois K Ω]
    (V V' : ValuationSubring Ω) (hV : IsAbove R K V.toSubring) (hV' : IsAbove R K V'.toSubring) :
    ∃ g : Ω ≃ₐ[K] Ω, g • V = V' := by sorry
