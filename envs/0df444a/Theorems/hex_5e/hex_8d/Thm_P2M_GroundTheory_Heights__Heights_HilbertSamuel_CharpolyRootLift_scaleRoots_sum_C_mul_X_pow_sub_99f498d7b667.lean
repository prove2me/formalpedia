-- Prove2me | Theorems.hex_5e.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_scaleRoots_sum_C_mul_X_pow_sub_99f498d7b667
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_scaleRoots_sum_C_mul_X_pow_sub_99f498d7b667
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:46:17.647789+00:00
-- url     : https://prove2.me/theorems/5e8d73c3-06ba-57e6-8acd-fe27f03c0235
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift scale Roots sum C mul X pow sub 99f498d7b667: P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift scale Roots su
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift scale Roots sum C mul X pow sub 99f498d7b667 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift scale Roots sum C mul X pow sub 99f498d7b667 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PCharpolyRootLift.lean#L68-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PCharpolyRootLift.lean#L68-L77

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_scaleRoots_sum_C_mul_X_pow_sub_99f498d7b667 {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) (b : ℕ → R) (hb : b 0 = 1)
    (t : R) :
    (∑ i ∈ Finset.range (n + 1), Polynomial.C (b i) * Polynomial.X ^ (n - i)).scaleRoots t =
      ∑ i ∈ Finset.range (n + 1), Polynomial.C (t ^ i * b i) * Polynomial.X ^ (n - i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«CharpolyRootLift».«scaleRoots_sum_C_mul_X_pow_sub» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_scaleRoots_sum_C_mul_X_pow_sub_99f498d7b667
