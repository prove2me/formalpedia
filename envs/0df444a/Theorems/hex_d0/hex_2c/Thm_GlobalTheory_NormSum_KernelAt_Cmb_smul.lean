-- Prove2me | Theorems.hex_d0.hex_2c.Thm_GlobalTheory_NormSum_KernelAt_Cmb_smul
-- name    : GlobalTheory.NormSum.KernelAt.Cmb.smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:03:46.621535+00:00
-- url     : https://prove2.me/theorems/d02c21d2-ecb2-5305-a7e1-93c1977f718c
-- title:
--   Cmb: smul
-- statement:
--   The Cmb construction uses the smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KernelAtPrimeEqSumTorsionTranslates.lean#L191-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/KernelAtPrimeEqSumTorsionTranslates.lean#L191-L196

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_8f.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLineStatement
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefiniteThetaPairTestVectorExpansionStatement
import Definitions.hex_a8.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KernelAtPrimeEqSumTorsionTranslates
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
variable {D : D7} {T : Tor D} {N N' : ℕ} {p : ℕ} [Fact p.Prime] {lam : Qbar →+* ℂ_[p]} {B : AddSubgroup (VC D N N')}
  {F₀ : VC D N N' → ℂ} {n : ℕ}

theorem GlobalTheory.NormSum.KernelAt.Cmb.smul {C C' : ℝ} {G : VC D N N' → ℂ} {c : ℂ} (hc : Bd lam C' c) (hG : Cmb D T lam B F₀ n C G) :
    Cmb D T lam B F₀ n (C' * C) (fun z => c * G z) := by sorry
