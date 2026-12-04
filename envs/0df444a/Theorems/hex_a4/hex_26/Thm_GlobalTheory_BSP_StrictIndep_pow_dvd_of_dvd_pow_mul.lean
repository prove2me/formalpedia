-- Prove2me | Theorems.hex_a4.hex_26.Thm_GlobalTheory_BSP_StrictIndep_pow_dvd_of_dvd_pow_mul
-- name    : GlobalTheory.BSP.StrictIndep.pow_dvd_of_dvd_pow_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:55:45.677858+00:00
-- url     : https://prove2.me/theorems/a4269fda-498a-5490-a209-62e856acb46c
-- title:
--   Strict Indep: pow dvd of dvd pow mul
-- statement:
--   The Strict Indep construction uses the pow dvd of dvd pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StrictIndepPowOfRegularPair.lean#L54-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StrictIndepPowOfRegularPair.lean#L54-L73

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_62.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StrictIndepPowOfRegularPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.StrictIndep
variable {S A : Type} [CommRing S] [CommRing A]

theorem GlobalTheory.BSP.StrictIndep.pow_dvd_of_dvd_pow_mul (s : S →+* A) (p q : S)
    (h1 : ∀ x : A, s p * x = 0 → x = 0)
    (h2 : ∀ x : A, s p ∣ s q * x → s p ∣ x) (n : ℕ) :
    ∀ (m : ℕ) (x : A), s q ^ n ∣ s p ^ m * x → s q ^ n ∣ x := by sorry
