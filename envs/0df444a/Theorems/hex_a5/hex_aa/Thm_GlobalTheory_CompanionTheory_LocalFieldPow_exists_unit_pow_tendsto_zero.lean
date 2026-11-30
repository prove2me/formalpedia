-- Prove2me | Theorems.hex_a5.hex_aa.Thm_GlobalTheory_CompanionTheory_LocalFieldPow_exists_unit_pow_tendsto_zero
-- name    : GlobalTheory.CompanionTheory.LocalFieldPow.exists_unit_pow_tendsto_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T05:21:19.580525+00:00
-- url     : https://prove2.me/theorems/a5aa2239-395b-5b3d-86e3-0b746d328058
-- title:
--   Local Field Pow: exists unit pow tendsto zero
-- statement:
--   The Local Field Pow construction uses the exists unit pow tendsto zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitPowTendstoZero.lean#L12-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitPowTendstoZero.lean#L12-L27

import Mathlib
import Definitions.hex_23.hex_cf.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanNecTemp
import Definitions.hex_b6.hex_e6.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_PropsCos
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_f0.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitPowTendstoZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalFieldPow
open ValuativeRel

theorem GlobalTheory.CompanionTheory.LocalFieldPow.exists_unit_pow_tendsto_zero : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k], ∃ t : kˣ, Tendsto (fun n : ℕ => (t : k) ^ n) atTop (𝓝 0) := by sorry
