-- Prove2me | Theorems.hex_83.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_BlocksLeadSandwich_eval_lineRestr_db99c9d069c3
-- name    : P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_BlocksLeadSandwich_eval_lineRestr_db99c9d069c3
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T11:41:18.852743+00:00
-- url     : https://prove2.me/theorems/83d0b0db-9f1e-5dc0-8401-4195772e1fcd
-- title:
--   P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Lower Bound Free Blocks Lead Sandwich eval line Restr db99c9d069c3: P2 M Ground Theory Heights  Heights Indefinite Row Side Full Heck
-- statement:
--   The P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Lower Bound Free Blocks Lead Sandwich eval line Restr db99c9d069c3 construction uses the P2 M Ground Theory Heights  Heights Indefinite Row Side Full Hecke Lower Bound Free Blocks Lead Sandwich eval line Restr db99c9d069c3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBlocksLeadSandwich.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PBlocksLeadSandwich.lean#L18-L26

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

theorem P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_BlocksLeadSandwich_eval_lineRestr_db99c9d069c3 {K : Type*} (p : MvPolynomial K ℚ) (a m : K → ℚ) (t : ℚ) :
    (lineRestr p a m).eval t = MvPolynomial.eval (fun k => m k + a k * t) p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«IndefiniteRowSideFullHecke».«LowerBoundFree».«BlocksLeadSandwich».«eval_lineRestr» := P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_BlocksLeadSandwich_eval_lineRestr_db99c9d069c3
