-- Prove2me | Theorems.hex_93.hex_98.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNefAlt_map_weightedHomogeneousComponent_c63fefd0e788
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNefAlt_map_weightedHomogeneousComponent_c63fefd0e788
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T16:36:32.402171+00:00
-- url     : https://prove2.me/theorems/939805e4-254a-5e83-882c-90769f9fe000
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Semiample Nef Alt map weighted Homogeneous Component c63fefd0e788: P2 M Ground Theory Heights  Heights Hilbert Samuel Semiample Nef Alt map weighted
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Semiample Nef Alt map weighted Homogeneous Component c63fefd0e788 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Semiample Nef Alt map weighted Homogeneous Component c63fefd0e788 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSemiampleNef.lean#L34-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSemiampleNef.lean#L34-L42

import Mathlib
import Definitions.hex_44.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSemiampleNef
import Definitions.hex_78.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PGeoNumCut
import Definitions.hex_c3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleMul
import Definitions.hex_0c.hex_6b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVocabDivCycle
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_d5.hex_f7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSemiampleNef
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.SemiampleNefAlt
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNefAlt_map_weightedHomogeneousComponent_c63fefd0e788 [DecidableEq K] (p : ℕ) (c : K → ℕ)
    (f : MvPolynomial (Σ k, ι k) ℤ) :
    MvPolynomial.map (Int.castRingHom (ZMod p))
        (weightedHomogeneousComponent (NumbersDVR.blockWeight ι) c f) =
      weightedHomogeneousComponent (NumbersDVR.blockWeight ι) c
        (MvPolynomial.map (Int.castRingHom (ZMod p)) f) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SemiampleNefAlt».«map_weightedHomogeneousComponent» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SemiampleNefAlt_map_weightedHomogeneousComponent_c63fefd0e788
