-- Prove2me | Theorems.hex_56.hex_48.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_BlocksLeadSandwich_eq_map_of_eval_nat_4c8f9a8262fe
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_BlocksLeadSandwich_eq_map_of_eval_nat_4c8f9a8262fe
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:41:07.189776+00:00
-- url     : https://prove2.me/theorems/56483561-9554-469a-9dad-4cdd46b48ffc
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Lower Bound Free Blocks Lead Sandwich eq map of eval nat 4c8f9a8262fe: P2 M Ground Theory Heights  Heights Indefinite Row Side Full H
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Lower Bound Free Blocks Lead Sandwich eq map of eval nat 4c8f9a8262fe construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Lower Bound Free Blocks Lead Sandwich eq map of eval nat 4c8f9a8262fe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBlocksLeadSandwich.lean#L28-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBlocksLeadSandwich.lean#L28-L36

import Mathlib
import Definitions.hex_12.hex_6f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsBlocksLeadSandwich
import Definitions.hex_ae.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEventualPolyLine
import Definitions.hex_bd.hex_8c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPolySandwich
import Definitions.hex_ac.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PBlocksLeadSandwich
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree.BlocksLeadSandwich

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_BlocksLeadSandwich_eq_map_of_eval_nat_4c8f9a8262fe {Q : Polynomial ℚ} {r : Polynomial ℝ}
    (h : ∀ t : ℕ, ((Q.eval (t : ℚ) : ℚ) : ℝ) = r.eval (t : ℝ)) : r = Q.map (algebraMap ℚ ℝ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«LowerBoundFree».«BlocksLeadSandwich».«eq_map_of_eval_nat» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_BlocksLeadSandwich_eq_map_of_eval_nat_4c8f9a8262fe
