-- Prove2me | Theorems.hex_72.hex_90.Thm_GlobalTheory_T_continuous_algebra_norm
-- name    : GlobalTheory.T.continuous_algebra_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:32:00.456666+00:00
-- url     : https://prove2.me/theorems/7290288f-c210-5bc6-bef5-368840f7dca1
-- title:
--   T: continuous algebra norm
-- statement:
--   The T construction uses the continuous algebra norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousAlgebraNormStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousAlgebraNormStatement.lean#L7-L8

import Mathlib
import Definitions.hex_94.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousAlgebraNorm
import Definitions.hex_59.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GTil
import Definitions.hex_2e.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousAlgebraNormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel NNReal ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.continuous_algebra_norm : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [MeasurableSpace E] [BorelSpace E] [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E] [Fact (Module.finrank F E = 2)], Continuous (Algebra.norm F : E → F) := by sorry
