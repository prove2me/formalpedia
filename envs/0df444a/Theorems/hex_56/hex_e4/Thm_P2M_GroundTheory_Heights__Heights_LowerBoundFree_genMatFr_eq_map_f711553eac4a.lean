-- Prove2me | Theorems.hex_56.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_genMatFr_eq_map_f711553eac4a
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_genMatFr_eq_map_f711553eac4a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:53:02.515957+00:00
-- url     : https://prove2.me/theorems/56e4e00d-ac52-598f-933d-4a9e83e31b11
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free gen Mat Fr eq map f711553eac4a: P2 M Ground Theory Heights  Heights Lower Bound Free gen Mat Fr eq map f711553eac4a
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free gen Mat Fr eq map f711553eac4a construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free gen Mat Fr eq map f711553eac4a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PGenLeadMinorNeZero.lean#L36-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PGenLeadMinorNeZero.lean#L36-L40

import Mathlib
import Definitions.hex_3b.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsGenLeadMinorNeZero
import Definitions.hex_52.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PGenLeadMinorNeZero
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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_genMatFr_eq_map_f711553eac4a (F : Type) [Field F] (Ψ : Type) (n : ℕ) (τ : Ψ) :
    genMatFr F Ψ n τ = (algebraMap (MvPolynomial (Ψ × Fin n × Fin n) F) (GenFrac F Ψ n)).mapMatrix
      (Matrix.of fun i j => (X (τ, i, j) : MvPolynomial (Ψ × Fin n × Fin n) F)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«genMatFr_eq_map» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_genMatFr_eq_map_f711553eac4a
