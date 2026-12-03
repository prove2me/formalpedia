-- Prove2me | Theorems.hex_d8.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_adjoin_ratios_eq_1fdb3f1e9878
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_adjoin_ratios_eq_1fdb3f1e9878
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:46:25.572662+00:00
-- url     : https://prove2.me/theorems/d8bc3cae-bca0-5b9d-811b-4d414537880f
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift adjoin ratios eq 1fdb3f1e9878: P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift adjoin ratios eq 1fdb3f1e9878
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift adjoin ratios eq 1fdb3f1e9878 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift adjoin ratios eq 1fdb3f1e9878 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PCharpolyRootLift.lean#L141-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PCharpolyRootLift.lean#L141-L152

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_adjoin_ratios_eq_1fdb3f1e9878 {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {l : Fin (D + 1) → Ω} {a : Fin (D + 1)} (ha : l a ≠ 0) :
    Algebra.adjoin ℚ (Set.range fun k : {k // k ≠ a} => l k.1 / l a) =
      Algebra.adjoin ℚ (Set.range fun k => l k / l a) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«CharpolyRootLift».«adjoin_ratios_eq» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_adjoin_ratios_eq_1fdb3f1e9878
