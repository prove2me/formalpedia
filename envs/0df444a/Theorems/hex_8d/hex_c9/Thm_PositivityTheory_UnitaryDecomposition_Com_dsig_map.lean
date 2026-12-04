-- Prove2me | Theorems.hex_8d.hex_c9.Thm_PositivityTheory_UnitaryDecomposition_Com_dsig_map
-- name    : PositivityTheory.UnitaryDecomposition.Com.dsig_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T08:04:13.721651+00:00
-- url     : https://prove2.me/theorems/8dc97943-e09d-5f8e-9a8e-2ac6e4c68d3a
-- title:
--   Com: dsig map
-- statement:
--   The Com construction uses the dsig map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/BranchingComatrices/ContDiffEmb.lean#L99-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/BranchingComatrices/ContDiffEmb.lean#L99-L112

import Definitions.hex_0f.hex_f9.Def_Development_WeilBound_CoreStatements_BranchingTraces_HeBranching
import Definitions.hex_a7.hex_ec.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_PhMeas
import Definitions.hex_77.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExpFromBlocks
import Definitions.hex_a3.hex_0c.Def_Development_WeilBound_CoreStatements_BranchingTraces_BranchingComatrices_ContDiffEmb
import Theorems.hex_a3.hex_17.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_blk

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

theorem PositivityTheory.UnitaryDecomposition.Com.dsig_map (hP : Intertw ε' e π σ P) {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε' X) {η : H}
    (hd : DifferentiableAt ℝ (fun t : ℝ => π (NormedSpace.exp ((t : ℂ) • blk e (X, 0))) η) 0) :
    P (PI.PhMeasCore.dsig π (blk e (X, 0)) η) = PI.PhMeasCore.dsig σ X (P η) := by sorry
