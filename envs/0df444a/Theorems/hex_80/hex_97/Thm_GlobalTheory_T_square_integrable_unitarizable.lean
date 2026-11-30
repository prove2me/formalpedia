-- Prove2me | Theorems.hex_80.hex_97.Thm_GlobalTheory_T_square_integrable_unitarizable
-- name    : GlobalTheory.T.square_integrable_unitarizable
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:13:36.00461+00:00
-- url     : https://prove2.me/theorems/809758d5-0728-5149-9640-bd4128491db5
-- title:
--   T: square integrable unitarizable
-- statement:
--   The T construction uses the square integrable unitarizable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SquareIntegrableUnitarizableStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SquareIntegrableUnitarizableStatement.lean#L9-L10

import Mathlib
import Definitions.hex_b0.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SquareIntegrableUnitarizable
import Definitions.hex_23.hex_cf.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanNecTemp
import Definitions.hex_b6.hex_e6.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_PropsCos
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_4a.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SquareIntegrableUnitarizableStatement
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

theorem GlobalTheory.T.square_integrable_unitarizable : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (x : IrrGL k), IsSqIntCoeff x.rep → IsUnitarisable x.rep := by sorry
