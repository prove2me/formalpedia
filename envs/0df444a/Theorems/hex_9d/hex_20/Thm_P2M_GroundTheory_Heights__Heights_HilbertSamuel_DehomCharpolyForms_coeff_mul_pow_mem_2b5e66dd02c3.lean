-- Prove2me | Theorems.hex_9d.hex_20.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_coeff_mul_pow_mem_2b5e66dd02c3
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_coeff_mul_pow_mem_2b5e66dd02c3
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:32:22.87743+00:00
-- url     : https://prove2.me/theorems/9d206313-6ab9-5fc7-8a77-f9d1bcf9d0a1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms coeff mul pow mem 2b5e66dd02c3: P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms coeff mul pow mem 2b5e66
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms coeff mul pow mem 2b5e66dd02c3 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms coeff mul pow mem 2b5e66dd02c3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDehomCharpolyForms.lean#L236-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDehomCharpolyForms.lean#L236-L265

import Mathlib
import Definitions.hex_0e.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDehomCharpolyForms
import Definitions.hex_aa.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFormsGeneric
import Definitions.hex_ba.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomCharpolyForms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.DehomCharpolyForms

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_coeff_mul_pow_mem_2b5e66dd02c3 {Ω : Type} [Field Ω] [CharZero Ω] (S : Set Ω) (P : IntermediateField ℚ Ω)
    [FiniteDimensional P Ω] (hP : P = IntermediateField.adjoin ℚ S) [IsIntegrallyClosed (Algebra.adjoin ℚ S)]
    (u : Ω) (s : P) (hs : s ≠ 0) (hint : IsIntegral (Algebra.adjoin ℚ S) ((s : Ω) * u)) (i : ℕ) :
    (((LinearMap.charpoly (Algebra.lmul P Ω u)).coeff i * s ^ (Module.finrank P Ω - i) : P) : Ω) ∈
      Algebra.adjoin ℚ S := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«DehomCharpolyForms».«coeff_mul_pow_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_coeff_mul_pow_mem_2b5e66dd02c3
