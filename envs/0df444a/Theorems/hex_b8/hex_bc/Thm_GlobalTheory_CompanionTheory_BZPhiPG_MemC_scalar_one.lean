-- Prove2me | Theorems.hex_b8.hex_bc.Thm_GlobalTheory_CompanionTheory_BZPhiPG_MemC_scalar_one
-- name    : GlobalTheory.CompanionTheory.BZPhiPG.MemC.scalar_one
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T22:43:30.526724+00:00
-- url     : https://prove2.me/theorems/b8bc85f5-ce34-5e73-b299-218e960e07f6
-- title:
--   Mem C: scalar one
-- statement:
--   The Mem C construction uses the scalar one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedEvaluationInduced.lean#L107-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClosedEvaluationInduced.lean#L107-L115

import Mathlib
import Definitions.hex_e2.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AvgVanish
import Definitions.hex_da.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantCompactSupportUnipotentStatement
import Definitions.hex_b4.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDecompositionStatement
import Definitions.hex_9e.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCompactModParabolicStatement
import Definitions.hex_6a.hex_29.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsOpenRightInvarianceLocalCoefficientStatement
import Definitions.hex_48.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicProjShiftedEmbeddingStatement
import Definitions.hex_e4.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipotentCommuteShiftedEmbeddingStatement
import Definitions.hex_2f.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoinvariantUnipotentActionTrivialStatement
import Definitions.hex_1f.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoinvariantLeviActionModulusStatement
import Definitions.hex_33.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusMirabolicBlockFactorStatement
import Definitions.hex_be.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralLinearChangeModulusStatement
import Definitions.hex_4a.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalConstancyTwistedTranslateStatement
import Definitions.hex_11.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedEvaluationInduced
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.BZPhiPG
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPhiPG GlobalTheory.CompanionTheory.BZPhiPG.MemC
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.BZPhiPG.MemC.scalar_one {i t : ℕ} (g : GL (Fin (i + 1)) k) (A : GL (Fin (t + 1)) k) :
    (dpow (i + 1) (-1 / 2) g * dpow (t + 1) (-1 / 2) A) * (dpow (t + 1) 1 A * (dpow (i + 1) (1 / 2) g * dpow (t + 1) (-1 / 2) A)) = 1 := by sorry
