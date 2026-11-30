-- Prove2me | Theorems.hex_c3.hex_f9.Thm_GlobalTheory_WDivE_coeff_vanish_mul
-- name    : GlobalTheory.WDivE.coeff_vanish_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:53:32.414332+00:00
-- url     : https://prove2.me/theorems/c3f97d49-55af-46ed-82fc-5dea7fc19c50
-- title:
--   WDiv E: coeff vanish mul
-- statement:
--   The WDiv E construction uses the coeff vanish mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WeierstrassDivisionEisensteinPowIntegral.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WeierstrassDivisionEisensteinPowIntegral.lean#L8-L16

import Mathlib
import Definitions.hex_32.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormPowLeNormFactorial
import Definitions.hex_b5.hex_23.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SndDualLiftAlgebraMap
import Definitions.hex_90.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeierstrassDivisionEisensteinPowIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.WDivE

theorem GlobalTheory.WDivE.coeff_vanish_mul {K : Type} [CommRing K] {F G : K⟦X⟧} {a b : ℕ}
    (hF : ∀ k, a < k → coeff k F = 0) (hG : ∀ k, b < k → coeff k G = 0) (k : ℕ) (hk : a + b < k) :
    coeff k (F * G) = 0 := by sorry
