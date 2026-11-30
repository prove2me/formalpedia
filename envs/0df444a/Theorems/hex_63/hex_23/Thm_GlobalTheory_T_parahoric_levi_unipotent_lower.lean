-- Prove2me | Theorems.hex_63.hex_23.Thm_GlobalTheory_T_parahoric_levi_unipotent_lower
-- name    : GlobalTheory.T.parahoric_levi_unipotent_lower
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:39:51.948993+00:00
-- url     : https://prove2.me/theorems/63231ae8-6b43-5db0-8113-434a39e5a4a8
-- title:
--   T: parahoric levi unipotent lower
-- statement:
--   The T construction uses the parahoric levi unipotent lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParahoricLeviUnipotentLowerStatement.lean#L6-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParahoricLeviUnipotentLowerStatement.lean#L6-L8

import Mathlib
import Definitions.hex_b6.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParahoricLeviUnipotentLower
import Definitions.hex_c9.hex_8a.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MetaplecticLowRank_LowC
import Definitions.hex_26.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParahoricLeviUnipotentLowerStatement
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

theorem GlobalTheory.T.parahoric_levi_unipotent_lower : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n s : ℕ) (d : Fin s → ℕ) (e : (Σ a, Fin (d a)) ≃ Fin n), ∀ g ∈ Gx k e,
    ∃ m ∈ (Gx k e).comap (leviEmb k e), ∃ x ∈ unipRad k e, ∃ c ∈ lowC k e, g = leviEmb k e m * x * c := by sorry
