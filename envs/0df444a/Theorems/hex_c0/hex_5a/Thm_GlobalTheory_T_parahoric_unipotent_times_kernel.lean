-- Prove2me | Theorems.hex_c0.hex_5a.Thm_GlobalTheory_T_parahoric_unipotent_times_kernel
-- name    : GlobalTheory.T.parahoric_unipotent_times_kernel
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:46:52.028473+00:00
-- url     : https://prove2.me/theorems/c05aeb85-e648-5a99-b9ed-ab398ba16c4b
-- title:
--   T: parahoric unipotent times kernel
-- statement:
--   The T construction uses the parahoric unipotent times kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParahoricUnipotentTimesKernelStatement.lean#L6-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParahoricUnipotentTimesKernelStatement.lean#L6-L8

import Mathlib
import Definitions.hex_9a.hex_94.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParahoricUnipotentTimesKernel
import Definitions.hex_c9.hex_8a.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MetaplecticLowRank_LowC
import Definitions.hex_3e.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParahoricUnipotentTimesKernelStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.LowerBoundConstant GlobalTheory GlobalTheory.Published GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.parahoric_unipotent_times_kernel : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n s : ℕ) (d : Fin s → ℕ) (e : (Σ a, Fin (d a)) ≃ Fin n), ∀ g ∈ Gx k e,
    ∃ u ∈ unipRad k e ⊓ KO k (Fin n), ∃ h ∈ KOne k (Fin n), g = u * h := by sorry
