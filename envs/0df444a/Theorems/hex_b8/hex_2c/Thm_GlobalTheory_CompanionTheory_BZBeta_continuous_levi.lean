-- Prove2me | Theorems.hex_b8.hex_2c.Thm_GlobalTheory_CompanionTheory_BZBeta_continuous_levi
-- name    : GlobalTheory.CompanionTheory.BZBeta.continuous_levi
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:38:20.011193+00:00
-- url     : https://prove2.me/theorems/b82c7a53-a890-5231-8e37-fedbc2a67560
-- title:
--   BZBeta: continuous levi
-- statement:
--   The BZBeta construction uses the continuous levi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicBetaCompactInduction.lean#L32-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicBetaCompactInduction.lean#L32-L50

import Mathlib
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_a0.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMirProj
import Definitions.hex_22.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCharacterEqStatement
import Definitions.hex_b3.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedKernelConjugation
import Definitions.hex_d5.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicBetaCompactInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.BZMir.Fun Matrix ValuativeRel GlobalTheory.SplitWeil
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZBeta
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.BZBeta.continuous_levi (n : ℕ) : Continuous (levi k n) := by sorry
