-- Prove2me | Theorems.hex_65.hex_a4.Thm_PositivityTheory_UnitaryDecomposition_Com_smooth_map
-- name    : PositivityTheory.UnitaryDecomposition.Com.smooth_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:42:11.044112+00:00
-- url     : https://prove2.me/theorems/65a4ab67-c874-552a-9b7a-4f690fadcf02
-- title:
--   Com: smooth map
-- statement:
--   The Com construction uses the smooth map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/BranchingComatrices/ContDiffEmb.lean#L92-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/BranchingComatrices/ContDiffEmb.lean#L92-L97

import Definitions.hex_0f.hex_f9.Def_Development_WeilBound_CoreStatements_BranchingTraces_HeBranching
import Definitions.hex_a7.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_PhMeas
import Definitions.hex_77.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpFromBlocks
import Definitions.hex_a3.hex_0c.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_ContDiffEmb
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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {H H' : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup H'] [InnerProductSpace ℂ H']
  {π : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ → (H →L[ℂ] H)} {σ : Matrix (Fin n) (Fin n) ℂ → (H' →L[ℂ] H')} {P : H →L[ℂ] H'}

theorem PositivityTheory.UnitaryDecomposition.Com.smooth_map (hF : Fits ε ε' e) (hP : Intertw ε' e π σ P) {η : H} (hη : η ∈ PI.PhMeasCore.smoothVecs (Jm ε) π) :
    P η ∈ PI.PhMeasCore.smoothVecs (Jm ε') σ := by sorry
