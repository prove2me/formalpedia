-- Prove2me | Theorems.hex_91.hex_d3.Thm_P2M_GlobalTheory_T_exists_unit_pow_tendsto_zero__83482cc825b5
-- name    : P2M_GlobalTheory_T_exists_unit_pow_tendsto_zero__83482cc825b5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T05:33:02.198019+00:00
-- url     : https://prove2.me/theorems/91d3b894-b28e-5006-be6e-930db089a354
-- title:
--   P2 M Global Theory T exists unit pow tendsto zero  83482cc825b5: P2 M Global Theory T exists unit pow tendsto zero  83482cc825b5
-- statement:
--   The P2 M Global Theory T exists unit pow tendsto zero  83482cc825b5 construction uses the P2 M Global Theory T exists unit pow tendsto zero  83482cc825b5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitPowTendstoZeroStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsUnitPowTendstoZeroStatement.lean#L9-L10

import Mathlib
import Definitions.hex_f0.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitPowTendstoZero
import Definitions.hex_23.hex_cf.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanNecTemp
import Definitions.hex_b6.hex_e6.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_PropsCos
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_38.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitPowTendstoZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL Filter Topology
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_unit_pow_tendsto_zero__83482cc825b5 : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], ∃ t : kˣ, Tendsto (fun n : ℕ => (t : k) ^ n) atTop (𝓝 0) := by sorry

alias «GlobalTheory».«T».«exists_unit_pow_tendsto_zero'» := P2M_GlobalTheory_T_exists_unit_pow_tendsto_zero__83482cc825b5
