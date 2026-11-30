-- Prove2me | Theorems.hex_5d.hex_60.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomNormPIntegral_inv_natCast_mem_02e5e9b6c5bc
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomNormPIntegral_inv_natCast_mem_02e5e9b6c5bc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:23:34.141531+00:00
-- url     : https://prove2.me/theorems/5d604da8-3ebe-5260-9024-19c5d50eeaaf
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Norm PIntegral inv nat Cast mem 02e5e9b6c5bc: P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Norm PIntegral inv nat Cast mem 02e5e9b6
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Norm PIntegral inv nat Cast mem 02e5e9b6c5bc construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Dehom Norm PIntegral inv nat Cast mem 02e5e9b6c5bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDehomNormPIntegral.lean#L20-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PDehomNormPIntegral.lean#L20-L24

import Mathlib
import Definitions.hex_30.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDehomNormPIntegral
import Definitions.hex_ba.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomCharpolyForms
import Definitions.hex_3a.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomNormPIntegral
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.DehomNormPIntegral

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomNormPIntegral_inv_natCast_mem_02e5e9b6c5bc {p : ℕ} [Fact p.Prime] {M : ℕ} (hM : ¬ p ∣ M) :
    ((M : ℚ)⁻¹) ∈ (Rat.padicValuation p).valuationSubring := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«DehomNormPIntegral».«inv_natCast_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomNormPIntegral_inv_natCast_mem_02e5e9b6c5bc
