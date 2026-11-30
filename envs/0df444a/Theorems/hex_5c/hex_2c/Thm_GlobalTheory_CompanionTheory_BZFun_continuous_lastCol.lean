-- Prove2me | Theorems.hex_5c.hex_2c.Thm_GlobalTheory_CompanionTheory_BZFun_continuous_lastCol
-- name    : GlobalTheory.CompanionTheory.BZFun.continuous_lastCol
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:41:51.341815+00:00
-- url     : https://prove2.me/theorems/5c2ceed4-cfec-5d4b-86e8-c2b630bdce4a
-- title:
--   BZFun: continuous last Col
-- statement:
--   The BZFun construction uses the continuous last Col property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaOpenMirabolic.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaOpenMirabolic.lean#L17-L22

import Mathlib
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_ec.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaOpenMirabolic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.BZMir.Fun GlobalTheory.SplitWeil
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZFun
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.BZFun.continuous_lastCol (n : ℕ) : Continuous (lastCol k (n := n)) := by sorry
