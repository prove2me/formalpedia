-- Prove2me | Theorems.hex_b1.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_algebraicIndependent_ratios_0e038f2a6c3f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_algebraicIndependent_ratios_0e038f2a6c3f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:46:21.982053+00:00
-- url     : https://prove2.me/theorems/b1ed56e2-bfa1-5fca-8860-ef8fd8096ba1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift algebraic Independent ratios 0e038f2a6c3f: P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift algebraic Indepen
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift algebraic Independent ratios 0e038f2a6c3f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift algebraic Independent ratios 0e038f2a6c3f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PCharpolyRootLift.lean#L121-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PCharpolyRootLift.lean#L121-L139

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_algebraicIndependent_ratios_0e038f2a6c3f {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {l : Fin (D + 1) → Ω}
    (hgen : ∀ (d : ℕ) (F : MvPolynomial (Fin (D + 1)) ℚ), F.IsHomogeneous d → aeval l F = 0 → F = 0)
    (a : Fin (D + 1)) :
    AlgebraicIndependent ℚ (fun k : {k // k ≠ a} => l k.1 / l a) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«CharpolyRootLift».«algebraicIndependent_ratios» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_algebraicIndependent_ratios_0e038f2a6c3f
