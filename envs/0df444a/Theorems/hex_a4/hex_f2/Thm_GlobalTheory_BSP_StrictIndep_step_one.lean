-- Prove2me | Theorems.hex_a4.hex_f2.Thm_GlobalTheory_BSP_StrictIndep_step_one
-- name    : GlobalTheory.BSP.StrictIndep.step_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:55:57.882648+00:00
-- url     : https://prove2.me/theorems/a4f29bcc-2c20-5512-a07b-bb8926661d59
-- title:
--   Strict Indep: step one
-- statement:
--   The Strict Indep construction uses the step one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StrictIndepPowOfRegularPair.lean#L75-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StrictIndepPowOfRegularPair.lean#L75-L115

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_62.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StrictIndepPowOfRegularPair
import Theorems.hex_cf.hex_7f.Thm_GlobalTheory_ExpImage_Solv_sum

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

theorem GlobalTheory.BSP.StrictIndep.step_one (s : S →+* A) (p q : S) {ι : Type} (b : ι → A)
    (h1 : ∀ x : A, s p * x = 0 → x = 0)
    (h2 : ∀ x : A, s p ∣ s q * x → s p ∣ x)
    (h3 : ∀ a : ι →₀ S, a.sum (fun i y => s y * b i) ∈ (Ideal.span {p} ⊔ Ideal.span {q}).map s →
      ∀ i, a i ∈ Ideal.span {p} ⊔ Ideal.span {q}) :
    ∀ (n : ℕ) (T : Finset ι) (c : ι → S),
      ∑ i ∈ T, s (c i) * b i ∈ Ideal.span ({s p, s q ^ n} : Set A) →
      ∀ i ∈ T, c i ∈ Ideal.span ({p, q ^ n} : Set S) := by sorry
