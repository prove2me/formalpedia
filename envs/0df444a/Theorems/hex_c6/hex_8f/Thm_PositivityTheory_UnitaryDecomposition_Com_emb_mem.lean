-- Prove2me | Theorems.hex_c6.hex_8f.Thm_PositivityTheory_UnitaryDecomposition_Com_emb_mem
-- name    : PositivityTheory.UnitaryDecomposition.Com.emb_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T00:45:09.003301+00:00
-- url     : https://prove2.me/theorems/c68f64f6-d5a3-5aea-a68a-5629ee749ff2
-- title:
--   Com: emb mem
-- statement:
--   The Com construction uses the emb mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/BranchingComatrices/ContDiffEmb.lean#L58-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/BranchingComatrices/ContDiffEmb.lean#L58-L61

import Definitions.hex_0f.hex_f9.Def_Development_WeilBound_CoreStatements_BranchingTraces_HeBranching
import Definitions.hex_a7.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_PhMeas
import Definitions.hex_77.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpFromBlocks
import Definitions.hex_a3.hex_0c.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_ContDiffEmb
import Theorems.hex_90.hex_73.Thm_Formalism_FourierDecayAlt_P_B2x3_emb_mem
import Theorems.hex_b3.hex_e9.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_R1_emb_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open PositivityTheory PositivityTheory.UnitaryDecomposition PositivityTheory.UnitaryDecomposition.Com
open Formalism.REAL PI.DSInfCharCap CompanionTheory.D.Upq.Sm
variable {n : ℕ} (e : Fin n ⊕ Unit ≃ Fin (n + 1))
variable {e} {ε : Fin (n + 1) → Bool} {ε' : Fin n → Bool}

theorem PositivityTheory.UnitaryDecomposition.Com.emb_mem (hF : Fits ε ε' e) {h : Matrix (Fin n) (Fin n) ℂ} (hh : hᴴ * Jm ε' * h = Jm ε') :
    (emb e h)ᴴ * Jm ε * emb e h = Jm ε := by sorry
