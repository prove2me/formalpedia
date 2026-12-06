-- Prove2me | Theorems.hex_da.hex_d0.Thm_GlobalTheory_StdAtPrime_exists_pow_mul_v_le_one_of_mem
-- name    : GlobalTheory.StdAtPrime.exists_pow_mul_v_le_one_of_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T19:05:35.505486+00:00
-- url     : https://prove2.me/theorems/dad0d67e-8a37-5414-a788-b234b735bd72
-- title:
--   Std At Prime: exists pow mul v le one of mem
-- statement:
--   The Std At Prime construction uses the exists pow mul v le one of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdelicMatrixExistsPrimePowClearsDenominatorsOver.lean#L8-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdelicMatrixExistsPrimePowClearsDenominatorsOver.lean#L8-L56

import Mathlib
import Definitions.hex_14.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BndMul
import Definitions.hex_12.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsBoundedPrimeToDenomGLAndInvOfEqOneOffFinite
import Definitions.hex_42.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicMatrixExistsPrimePowClearsDenominatorsOver
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.StdAtPrime

theorem GlobalTheory.StdAtPrime.exists_pow_mul_v_le_one_of_mem {E : Type} [Field E] [NumberField E]
    (p : ℕ) (hp : p.Prime) (Q : HeightOneSpectrum (𝓞 E)) (hpQ : (p : 𝓞 E) ∈ Q.asIdeal)
    (x : Q.adicCompletion E) :
    ∃ a : ℕ, ∀ d : ℕ, a ≤ d → Valued.v (((p ^ d : ℕ) : Q.adicCompletion E) * x) ≤ 1 := by sorry
