-- Prove2me | Theorems.hex_6c.hex_09.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_shortLatticeBasis_33534a7449e1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_shortLatticeBasis_33534a7449e1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:27:17.577366+00:00
-- url     : https://prove2.me/theorems/6c093db5-9a2e-5a6b-ad77-7cd70e2980ff
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel exists short Lattice Basis 33534a7449e1: P2 M Ground Theory Heights  Heights Hilbert Samuel exists short Lattice Basis 33534a7449e1
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel exists short Lattice Basis 33534a7449e1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel exists short Lattice Basis 33534a7449e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/UnipotentCharacter.lean#L36-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/UnipotentCharacter.lean#L36-L50

import Mathlib
import Definitions.hex_04.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEuclideanSections
import Definitions.hex_77.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLatticeCount
import Definitions.hex_aa.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSmallBallVolume
import Definitions.hex_4e.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_UnipotentCharacter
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Asymptotics Module
noncomputable section
variable {r : ℕ}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_shortLatticeBasis_33534a7449e1 (L : Submodule ℤ (EuclideanSpace ℝ (Fin r))) [DiscreteTopology L]
    [IsZLattice ℝ L] (S : Set (EuclideanSpace ℝ (Fin r))) (hSL : S ⊆ L)
    (hLS : (L : Set (EuclideanSpace ℝ (Fin r))) ⊆ Submodule.span ℝ S) {c : ℝ} (hc : ∀ v ∈ S, ‖v‖ ≤ c) :
    Nonempty (ShortLatticeBasis L c) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«exists_shortLatticeBasis» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_shortLatticeBasis_33534a7449e1
