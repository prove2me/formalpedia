-- Prove2me | Theorems.hex_ac.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_genMat0Fr_eq_map_5091fddf95c9
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_genMat0Fr_eq_map_5091fddf95c9
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:52:34.383999+00:00
-- url     : https://prove2.me/theorems/ac4ccdb2-2760-4acb-825c-bb301ad09e11
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free gen Mat0 Fr eq map 5091fddf95c9: P2 M Ground Theory Heights  Heights Lower Bound Free gen Mat0 Fr eq map 5091fddf95c9
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free gen Mat0 Fr eq map 5091fddf95c9 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free gen Mat0 Fr eq map 5091fddf95c9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/GenMat0FrEqMap.lean#L12-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/GenMat0FrEqMap.lean#L12-L18

import Mathlib
import Definitions.hex_b0.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_ObjectsTied
import Definitions.hex_52.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PGenLeadMinorNeZero
import Definitions.hex_f4.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_GenMat0FrEqMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_genMat0Fr_eq_map_5091fddf95c9 (F : Type) [Field F] (Ψ : Type) (n j : ℕ) (τ : Ψ) :
    genMat0Fr F Ψ n j τ = (algebraMap (MvPolynomial (Ψ × Fin n × Fin n) F) (GenFrac F Ψ n)).mapMatrix
      (Matrix.of fun (p q : Fin n) => if (p : ℕ) < j ∧ j ≤ (q : ℕ) then 0 else
        (X (τ, p, q) : MvPolynomial (Ψ × Fin n × Fin n) F)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«genMat0Fr_eq_map» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_genMat0Fr_eq_map_5091fddf95c9
