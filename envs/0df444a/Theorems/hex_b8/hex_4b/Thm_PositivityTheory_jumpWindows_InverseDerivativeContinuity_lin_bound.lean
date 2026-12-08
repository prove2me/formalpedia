-- Prove2me | Theorems.hex_b8.hex_4b.Thm_PositivityTheory_jumpWindows_InverseDerivativeContinuity_lin_bound
-- name    : PositivityTheory.jumpWindows.InverseDerivativeContinuity.lin_bound
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T02:13:24.825787+00:00
-- url     : https://prove2.me/theorems/b84ba146-7189-511c-b99c-df182f10e6db
-- title:
--   Inverse Derivative Continuity: lin bound
-- statement:
--   The Inverse Derivative Continuity construction uses the lin bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/InverseDerivativeContinuity.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/InverseDerivativeContinuity.lean#L13-L15

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
import Definitions.hex_bf.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CuspRapidDecaySiegelGL
import Definitions.hex_22.hex_b4.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_InverseDerivativeContinuity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.InverseDerivativeContinuity

theorem PositivityTheory.jumpWindows.InverseDerivativeContinuity.lin_bound {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] (L : V →ₗ[ℝ] W) : ∃ K, 0 ≤ K ∧ ∀ x, ‖L x‖ ≤ K * ‖x‖ := by sorry
