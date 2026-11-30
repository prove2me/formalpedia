-- Prove2me | Theorems.hex_68.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtDx_mem_xId
-- name    : GlobalTheory.CompanionTheory.Ar.Num.PtDx.mem_xId
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:34:36.329137+00:00
-- url     : https://prove2.me/theorems/6884bef7-aff9-51b9-a7c3-246e2080ae85
-- title:
--   Pt Dx: mem x Id
-- statement:
--   The Pt Dx construction uses the mem x Id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MemFirstLatticeIff.lean#L65-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MemFirstLatticeIff.lean#L65-L81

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

theorem GlobalTheory.CompanionTheory.Ar.Num.PtDx.mem_xId (D : LieLatticeData C F n Sg r s) (χ : F → C) (i : Fin n) (c : C) :
    c ∈ D.xId χ i ↔ ∃ g ∈ D.M, ∀ x : Fin n → F, (∀ j : Fin n, (i : ℕ) + 1 ≤ (j : ℕ) → x j = 0) →
      g x = c * χ (x i) := by sorry
