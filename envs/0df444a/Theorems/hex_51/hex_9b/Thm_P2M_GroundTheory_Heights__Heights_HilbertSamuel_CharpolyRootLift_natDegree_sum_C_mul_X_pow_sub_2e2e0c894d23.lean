-- Prove2me | Theorems.hex_51.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_natDegree_sum_C_mul_X_pow_sub_2e2e0c894d23
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_natDegree_sum_C_mul_X_pow_sub_2e2e0c894d23
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:46:22.243154+00:00
-- url     : https://prove2.me/theorems/519b85fc-4d09-5435-bcc9-f48c51a67488
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift nat Degree sum C mul X pow sub 2e2e0c894d23: P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift nat Degree sum
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift nat Degree sum C mul X pow sub 2e2e0c894d23 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift nat Degree sum C mul X pow sub 2e2e0c894d23 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PCharpolyRootLift.lean#L59-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PCharpolyRootLift.lean#L59-L66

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_natDegree_sum_C_mul_X_pow_sub_2e2e0c894d23 {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) (b : ℕ → R) (hb : b 0 = 1) :
    (∑ i ∈ Finset.range (n + 1), Polynomial.C (b i) * Polynomial.X ^ (n - i)).natDegree = n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«CharpolyRootLift».«natDegree_sum_C_mul_X_pow_sub» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_natDegree_sum_C_mul_X_pow_sub_2e2e0c894d23
