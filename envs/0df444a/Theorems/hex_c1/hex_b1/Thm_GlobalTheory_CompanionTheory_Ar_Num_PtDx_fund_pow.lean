-- Prove2me | Theorems.hex_c1.hex_b1.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtDx_fund_pow
-- name    : GlobalTheory.CompanionTheory.Ar.Num.PtDx.fund_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:34:36.450122+00:00
-- url     : https://prove2.me/theorems/c1b1f95e-11ab-5853-8e2d-e622422b099a
-- title:
--   Pt Dx: fund pow
-- statement:
--   The Pt Dx construction uses the fund pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MemFirstLatticeIff.lean#L97-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MemFirstLatticeIff.lean#L97-L111

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_1f.hex_6d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemFlagSubIff
import Definitions.hex_a9.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemFirstLatticeIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PtDx
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.GR ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up
variable {o C : Type} [CommRing o] [Field C] [Algebra o C] (RC : Subalgebra o C)
  {F : Type} [Field F] {n : ℕ}
variable {Sg : Type} {r s : Sg → ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Num.PtDx.fund_pow (p : ℕ) [hp : Fact p.Prime] (σ : MulChar F RC) (hσ : IsFund p σ) (k : ℕ) :
    IsFund p (σ ^ p ^ k) := by sorry
