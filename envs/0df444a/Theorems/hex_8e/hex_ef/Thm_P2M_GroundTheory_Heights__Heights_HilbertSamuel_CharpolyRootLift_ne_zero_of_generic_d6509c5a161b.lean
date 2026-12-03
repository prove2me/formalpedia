-- Prove2me | Theorems.hex_8e.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_ne_zero_of_generic_d6509c5a161b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_ne_zero_of_generic_d6509c5a161b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T23:46:20.701599+00:00
-- url     : https://prove2.me/theorems/8eef99a4-60e4-55fa-b0b9-6f2c74b07c97
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift ne zero of generic d6509c5a161b: P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift ne zero of generic d6509c5a
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift ne zero of generic d6509c5a161b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift ne zero of generic d6509c5a161b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PCharpolyRootLift.lean#L105-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PCharpolyRootLift.lean#L105-L108

import Mathlib
import Definitions.hex_34.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCharpolyRootLift
import Definitions.hex_77.hex_e2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsRingHomExtendOfIsIntegral
import Definitions.hex_2d.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PCharpolyRootLift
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.CharpolyRootLift

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_ne_zero_of_generic_d6509c5a161b {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {l : Fin (D + 1) → Ω}
    (hgen : ∀ (d : ℕ) (F : MvPolynomial (Fin (D + 1)) ℚ), F.IsHomogeneous d → aeval l F = 0 → F = 0)
    (k : Fin (D + 1)) : l k ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«CharpolyRootLift».«ne_zero_of_generic» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_ne_zero_of_generic_d6509c5a161b
