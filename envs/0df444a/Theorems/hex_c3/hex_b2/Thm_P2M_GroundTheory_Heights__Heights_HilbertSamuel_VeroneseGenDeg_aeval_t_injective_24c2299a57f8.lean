-- Prove2me | Theorems.hex_c3.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_aeval_t_injective_24c2299a57f8
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_aeval_t_injective_24c2299a57f8
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:17:52.878635+00:00
-- url     : https://prove2.me/theorems/c3b22aef-3d2e-594f-a5db-e0c127b5ce15
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gen Deg aeval t injective 24c2299a57f8: P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gen Deg aeval t injective 24c2299a57f8
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gen Deg aeval t injective 24c2299a57f8 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Veronese Gen Deg aeval t injective 24c2299a57f8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGenDeg.lean#L38-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PVeroneseGenDeg.lean#L38-L51

import Mathlib
import Definitions.hex_5d.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSecondVeroneseParts
import Definitions.hex_ae.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionsRank
import Definitions.hex_ba.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PVeroneseGenDeg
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter fwdDiff
open scoped Pointwise
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.VeroneseGenDeg

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_aeval_t_injective_24c2299a57f8 (D : ℕ) :
    Function.Injective (aeval (Veronese.t D) : MvPolynomial (Fin (D + 1)) ℤ →ₐ[ℤ] Veronese.Fld D) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«VeroneseGenDeg».«aeval_t_injective» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_VeroneseGenDeg_aeval_t_injective_24c2299a57f8
