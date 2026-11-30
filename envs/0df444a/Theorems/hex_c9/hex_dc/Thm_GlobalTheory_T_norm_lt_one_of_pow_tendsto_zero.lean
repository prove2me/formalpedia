-- Prove2me | Theorems.hex_c9.hex_dc.Thm_GlobalTheory_T_norm_lt_one_of_pow_tendsto_zero
-- name    : GlobalTheory.T.norm_lt_one_of_pow_tendsto_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:24:47.515211+00:00
-- url     : https://prove2.me/theorems/c9dc9b78-f608-5d2f-9a88-9419dd6aa0d5
-- title:
--   T: norm lt one of pow tendsto zero
-- statement:
--   The T construction uses the norm lt one of pow tendsto zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormLtOneOfPowTendstoZeroStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormLtOneOfPowTendstoZeroStatement.lean#L9-L10

import Mathlib
import Definitions.hex_c7.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormLtOneOfPowTendstoZero
import Definitions.hex_23.hex_cf.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanNecTemp
import Definitions.hex_b6.hex_e6.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_PropsCos
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_35.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormLtOneOfPowTendstoZeroStatement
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

theorem GlobalTheory.T.norm_lt_one_of_pow_tendsto_zero : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (t : kˣ), Tendsto (fun n : ℕ => (t : k) ^ n) atTop (𝓝 0) → nabs k t < 1 := by sorry
