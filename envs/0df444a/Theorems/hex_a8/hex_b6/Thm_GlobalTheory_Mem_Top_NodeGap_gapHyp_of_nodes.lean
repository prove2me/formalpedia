-- Prove2me | Theorems.hex_a8.hex_b6.Thm_GlobalTheory_Mem_Top_NodeGap_gapHyp_of_nodes
-- name    : GlobalTheory.Mem.Top.NodeGap.gapHyp_of_nodes
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:26:33.692194+00:00
-- url     : https://prove2.me/theorems/a8b6d7a2-d4a2-5e9c-8f7e-8a4e0e3a9c07
-- title:
--   Node Gap: gap Hyp of nodes
-- statement:
--   The Node Gap construction uses the gap Hyp of nodes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GapHypOfNodes.lean#L10-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GapHypOfNodes.lean#L10-L23

import Mathlib
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_c0.hex_40.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_ConcreteSettingExists
import Definitions.hex_f2.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyNodeGapGeRankPow
import Definitions.hex_c2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GapHypOfNodes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.Mem GlobalTheory.Mem.Top
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.NodeGap

theorem GlobalTheory.Mem.Top.NodeGap.gapHyp_of_nodes (D : D7) (hm : 1801 ≤ D.R.m) (h : ℕ) (hh : 16 * (D.R.r : ℝ) ^ 19 ≤ (h : ℝ))
    (hb : ∀ τ, ∃ b1 : ℤ, ∀ j : Fin D.R.m, (D.hc τ).b j = (b1 : ℚ) + (j.1 : ℚ) * (h : ℚ)) :
    Formalism.L2.SG.ConcreteSettingExists.GapHyp D := by sorry
