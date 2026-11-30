-- Prove2me | Theorems.hex_5a.hex_28.Thm_GlobalTheory_GLm_TailClass_upperLeftBlock_blockDiagExtendByIdentity_conj
-- name    : GlobalTheory.GLm.TailClass.upperLeftBlock_blockDiagExtendByIdentity_conj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T20:15:36.865544+00:00
-- url     : https://prove2.me/theorems/5a28558e-de25-5c40-acf0-c1d6fc257c1f
-- title:
--   Tail Class: upper Left Block block Diag Extend By Identity conj
-- statement:
--   The Tail Class construction uses the upper Left Block block Diag Extend By Identity conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsMirabolicConjInvariantTwistedTailMeanFun.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsMirabolicConjInvariantTwistedTailMeanFun.lean#L33-L35

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_a7.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsMirabolicConjInvariantTwistedTailMeanFun
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.TailClass
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime] {m k : ℕ}

theorem GlobalTheory.GLm.TailClass.upperLeftBlock_blockDiagExtendByIdentity_conj (A B : Mt g m) (X : Mt g (m + k)) : tl m (dM k A * X * dM k B) = A * tl m X * B := by sorry
