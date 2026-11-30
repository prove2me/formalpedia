-- Prove2me | Theorems.hex_70.hex_6e.Thm_GlobalTheory_Alc_hwRowSum_succ_eq_mul
-- name    : GlobalTheory.Alc.hwRowSum_succ_eq_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:13:44.888624+00:00
-- url     : https://prove2.me/theorems/706e9d0f-fa61-5889-a42a-3b73594c5fde
-- title:
--   Alc: hw Row Sum succ eq mul
-- statement:
--   The Alc construction uses the hw Row Sum succ eq mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TraceGlMatrixUnitPowHighestWeightMod.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TraceGlMatrixUnitPowHighestWeightMod.lean#L19-L22

import Mathlib
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_53.hex_24.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GlMatrixUnitPowCommutatorAndTraceCentralStatement
import Definitions.hex_a4.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TraceGlMatrixUnitPowHighestWeightMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
noncomputable section
open GlobalTheory GlobalTheory.Alc

theorem GlobalTheory.Alc.hwRowSum_succ_eq_mul (R : Type) [CommRing R] {N : ℕ} (μ : Fin N → R) (k : ℕ) (i : Fin N) :
    hwRowSum R μ (k + 1) i = ∑ m, hcMat R μ i m * hwRowSum R μ k m := by sorry
