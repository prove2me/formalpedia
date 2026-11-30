-- Prove2me | Theorems.hex_80.hex_5f.Thm_GlobalTheory_CompanionTheory_Ar_Num_HaSteps_SlopeTestRemainingChoices_pow_mem_dId
-- name    : GlobalTheory.CompanionTheory.Ar.Num.HaSteps.SlopeTestRemainingChoices.pow_mem_dId
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T10:37:05.713374+00:00
-- url     : https://prove2.me/theorems/805f6b75-3d65-50b2-8ec2-e42ccd4e27f3
-- title:
--   Slope Test Remaining Choices: pow mem d Id
-- statement:
--   The Slope Test Remaining Choices construction uses the pow mem d Id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HodgeDivisorIdealLattice.lean#L98-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HodgeDivisorIdealLattice.lean#L98-L113

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_ca.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeTestPointMembership
import Definitions.hex_47.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemOfTestIdeal
import Definitions.hex_df.hex_48.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowSpanLocFreeBaseChange
import Definitions.hex_3f.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeGoodBaseChange
import Definitions.hex_df.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_KernelGraphBaseChangeHolds
import Definitions.hex_a4.hex_51.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeSecondGoodness
import Definitions.hex_4b.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeAnnihilatorLatticeHolds
import Definitions.hex_5e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeDivisorIdealLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.HaSteps GlobalTheory.CompanionTheory.Ar.Num.HaSteps.SlopeTestRemainingChoices
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
variable {F : Type} [Zero F] [One F] [Fintype F] {n : ℕ} {Sg : Type} {r s : Sg → ℕ}
  {D : LieLatticeData Ω F n Sg r s} {R : Subalgebra o Ω} {p : ℕ} {w : Ω} {χ : Sg → F → Ω}

theorem GlobalTheory.CompanionTheory.Ar.Num.HaSteps.SlopeTestRemainingChoices.pow_mem_dId (hc : CharData R p w χ) (τ : Sg) (i : Fin n) :
    ∃ m : ℕ, (p : Ω) ^ m ∈ D.dId R p (χ τ) i := by sorry
