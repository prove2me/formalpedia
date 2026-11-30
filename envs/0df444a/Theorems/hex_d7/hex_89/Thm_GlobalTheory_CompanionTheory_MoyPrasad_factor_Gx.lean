-- Prove2me | Theorems.hex_d7.hex_89.Thm_GlobalTheory_CompanionTheory_MoyPrasad_factor_Gx
-- name    : GlobalTheory.CompanionTheory.MoyPrasad.factor_Gx
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:29:18.962132+00:00
-- url     : https://prove2.me/theorems/d789b47c-e6a9-5187-9458-8e6a41bf652c
-- title:
--   Moy Prasad: factor Gx
-- statement:
--   The Moy Prasad construction uses the factor Gx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParahoricLeviUnipotentLower.lean#L10-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ParahoricLeviUnipotentLower.lean#L10-L27

import Mathlib
import Definitions.hex_c9.hex_8a.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MetaplecticLowRank_LowC
import Definitions.hex_3e.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParahoricUnipotentTimesKernelStatement
import Definitions.hex_a8.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwahoriLeviUnipotentFactorStatement
import Definitions.hex_b6.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParahoricLeviUnipotentLower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.LowerBoundConstant GlobalTheory GlobalTheory.Published GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MoyPrasad

theorem GlobalTheory.CompanionTheory.MoyPrasad.factor_Gx : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n s : ℕ) (d : Fin s → ℕ) (e : (Σ a, Fin (d a)) ≃ Fin n), ∀ g ∈ Gx k e,
    ∃ m ∈ (Gx k e).comap (leviEmb k e), ∃ x ∈ unipRad k e, ∃ c ∈ lowC k e, g = leviEmb k e m * x * c := by sorry
