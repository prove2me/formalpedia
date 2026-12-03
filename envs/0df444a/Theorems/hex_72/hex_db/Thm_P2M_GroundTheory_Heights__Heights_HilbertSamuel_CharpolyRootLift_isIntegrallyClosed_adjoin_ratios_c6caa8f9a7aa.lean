-- Prove2me | Theorems.hex_72.hex_db.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_isIntegrallyClosed_adjoin_ratios_c6caa8f9a7aa
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_isIntegrallyClosed_adjoin_ratios_c6caa8f9a7aa
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T23:46:25.619593+00:00
-- url     : https://prove2.me/theorems/72db2e39-1c70-5671-be31-57adaf9d1337
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift is Integrally Closed adjoin ratios c6caa8f9a7aa: P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift is Integral
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift is Integrally Closed adjoin ratios c6caa8f9a7aa construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Charpoly Root Lift is Integrally Closed adjoin ratios c6caa8f9a7aa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PCharpolyRootLift.lean#L167-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PCharpolyRootLift.lean#L167-L173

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_isIntegrallyClosed_adjoin_ratios_c6caa8f9a7aa {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {l : Fin (D + 1) → Ω}
    (hgen : ∀ (d : ℕ) (F : MvPolynomial (Fin (D + 1)) ℚ), F.IsHomogeneous d → aeval l F = 0 → F = 0)
    (a : Fin (D + 1)) :
    IsIntegrallyClosed (Algebra.adjoin ℚ (Set.range fun k => l k / l a)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«CharpolyRootLift».«isIntegrallyClosed_adjoin_ratios» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_CharpolyRootLift_isIntegrallyClosed_adjoin_ratios_c6caa8f9a7aa
