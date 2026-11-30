-- Prove2me | Theorems.hex_53.hex_56.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_coeff_mem_of_eval_mem_5485e93303ca
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_coeff_mem_of_eval_mem_5485e93303ca
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:32:14.934806+00:00
-- url     : https://prove2.me/theorems/5356abd3-beab-5c2d-901b-f0f0f324b6fb
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms coeff mem of eval mem 5485e93303ca: P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms coeff mem of eval me
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms coeff mem of eval mem 5485e93303ca construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Charpoly Forms coeff mem of eval mem 5485e93303ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDehomCharpolyForms.lean#L194-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDehomCharpolyForms.lean#L194-L223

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_coeff_mem_of_eval_mem_5485e93303ca {K : Type*} [Field K] [CharZero K] (B : Subring K) {g : Polynomial K} {n : ℕ}
    (hdeg : g.natDegree ≤ n) (hval : ∀ q : ℕ, g.eval (q : K) ∈ B) (hQ : ∀ q : ℚ, (q : K) ∈ B) (i : ℕ) :
    g.coeff i ∈ B := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«DehomCharpolyForms».«coeff_mem_of_eval_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_coeff_mem_of_eval_mem_5485e93303ca
