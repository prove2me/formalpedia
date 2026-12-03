-- Prove2me | Theorems.hex_c3.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_exists_ratio_equiv_150efca2176c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_exists_ratio_equiv_150efca2176c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T23:46:17.640698+00:00
-- url     : https://prove2.me/theorems/c3b37db3-e6f4-569c-92c4-64594a5b2e31
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift exists ratio equiv 150efca2176c: P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift exists ratio equiv 150efca2
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift exists ratio equiv 150efca2176c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift exists ratio equiv 150efca2176c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PCharpolyRootLift.lean#L154-L165
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PCharpolyRootLift.lean#L154-L165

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_exists_ratio_equiv_150efca2176c {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {l : Fin (D + 1) → Ω}
    (hgen : ∀ (d : ℕ) (F : MvPolynomial (Fin (D + 1)) ℚ), F.IsHomogeneous d → aeval l F = 0 → F = 0)
    (a : Fin (D + 1)) :
    ∃ e : MvPolynomial {k // k ≠ a} ℚ ≃ₐ[ℚ] Algebra.adjoin ℚ (Set.range fun k => l k / l a),
      ∀ k : {k // k ≠ a}, (e (X k) : Ω) = l k.1 / l a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«CharpolyRootLift».«exists_ratio_equiv» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_exists_ratio_equiv_150efca2176c
