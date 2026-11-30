-- Prove2me | Theorems.hex_bb.hex_25.Thm_GlobalTheory_NormSum_KernelAt_Hf_add_left
-- name    : GlobalTheory.NormSum.KernelAt.Hf_add_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:01:24.096127+00:00
-- url     : https://prove2.me/theorems/bb25e243-cfbc-552d-b439-998b257b9d5f
-- title:
--   Kernel At: Hf add left
-- statement:
--   The Kernel At construction uses the Hf add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KernelAtPrimeEqSumTorsionTranslates.lean#L153-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KernelAtPrimeEqSumTorsionTranslates.lean#L153-L155

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTestVectorExpansionStatement
import Definitions.hex_a8.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelAtPrimeEqSumTorsionTranslates
import Theorems.hex_bf.hex_15.Thm_GlobalTheory_NormSum_Expand_Hf_add_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.KernelAt

theorem GlobalTheory.NormSum.KernelAt.Hf_add_left (D : D7) (T : Tor D) {N N' : ℕ} (x y z : VC D N N') :
    Hf D T (x + y) z = Hf D T x z + Hf D T y z := by sorry
