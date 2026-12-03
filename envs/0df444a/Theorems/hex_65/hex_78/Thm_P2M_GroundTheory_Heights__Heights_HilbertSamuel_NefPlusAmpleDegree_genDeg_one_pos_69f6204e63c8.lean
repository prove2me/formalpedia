-- Prove2me | Theorems.hex_65.hex_78.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefPlusAmpleDegree_genDeg_one_pos_69f6204e63c8
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefPlusAmpleDegree_genDeg_one_pos_69f6204e63c8
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T23:19:13.812742+00:00
-- url     : https://prove2.me/theorems/657842d0-0336-5978-b833-f19709b431d1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Nef Plus Ample Degree gen Deg one pos 69f6204e63c8: P2 M Ground Theory Heights  Heights Hilbert Samuel Nef Plus Ample Degree gen Deg one pos 69f6204e
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Nef Plus Ample Degree gen Deg one pos 69f6204e63c8 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Nef Plus Ample Degree gen Deg one pos 69f6204e63c8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNefPlusAmpleDegree.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PNefPlusAmpleDegree.lean#L20-L27

import Mathlib
import Definitions.hex_84.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNefPlusAmpleDegree
import Definitions.hex_f9.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenDegAmple
import Definitions.hex_36.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PShiftDegreePolynomial
import Definitions.hex_27.hex_d8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefAmpleGeneric
import Definitions.hex_db.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PCurvePointsFinite
import Definitions.hex_99.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenDegTwist
import Definitions.hex_0a.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_AssemblyBridgeFull
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_ac.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PNefPlusAmpleDegree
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.NefPlusAmpleDegree

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefPlusAmpleDegree_genDeg_one_pos_69f6204e63c8 (hA : GenDegAmple.Statement) {K : Type} [Fintype K] {ι : K → Type}
    [∀ k, Fintype (ι k)] {W : Ideal (MRing ι)} {d : ℕ} (hW : IsArithVar W (d + 1)) :
    0 < genDeg W d 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«NefPlusAmpleDegree».«genDeg_one_pos» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_NefPlusAmpleDegree_genDeg_one_pos_69f6204e63c8
