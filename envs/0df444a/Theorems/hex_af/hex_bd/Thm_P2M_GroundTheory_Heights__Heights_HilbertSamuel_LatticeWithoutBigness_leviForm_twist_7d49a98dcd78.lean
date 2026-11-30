-- Prove2me | Theorems.hex_af.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LatticeWithoutBigness_leviForm_twist_7d49a98dcd78
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_LatticeWithoutBigness_leviForm_twist_7d49a98dcd78
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:22:44.397907+00:00
-- url     : https://prove2.me/theorems/afbd451b-e37b-57a9-ae69-23b9a77c0071
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Lattice Without Bigness levi Form twist 7d49a98dcd78: P2 M Ground Theory Heights  Heights Hilbert Samuel Lattice Without Bigness levi Form twist 7d49
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Lattice Without Bigness levi Form twist 7d49a98dcd78 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Lattice Without Bigness levi Form twist 7d49a98dcd78 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsSmallOfArVolPPos.lean#L46-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ExistsSmallOfArVolPPos.lean#L46-L61

import Mathlib
import Definitions.hex_9f.hex_c1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTopConstantTwist
import Definitions.hex_5d.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBirationalModelExists
import Definitions.hex_6a.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSmallSectionPointHeight
import Definitions.hex_18.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCurvePointsFinite
import Definitions.hex_15.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveComplexPoint
import Definitions.hex_89.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveIsOrbit
import Definitions.hex_08.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PPtsIntegralZeroLowerNE
import Definitions.hex_1f.hex_5e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDerived
import Definitions.hex_eb.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsSmallOfArVolPPos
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2 Filter Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.LatticeWithoutBigness
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_LatticeWithoutBigness_leviForm_twist_7d49a98dcd78 (A : ReciprocityTheory.ChartRestriction.G.Geo.HermLine ι) (c : ℝ) {z : (Σ k, ι k) → ℂ} (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0)
    (w : (Σ k, ι k) → ℂ) :
    leviForm (fun z => Real.log ((A.tensor (constLine c)).h z)) z w =
      leviForm (fun z => Real.log (A.h z)) z w := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«LatticeWithoutBigness».«leviForm_twist» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_LatticeWithoutBigness_leviForm_twist_7d49a98dcd78
