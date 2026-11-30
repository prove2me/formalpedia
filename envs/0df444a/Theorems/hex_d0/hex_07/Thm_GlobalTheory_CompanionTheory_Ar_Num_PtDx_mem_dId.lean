-- Prove2me | Theorems.hex_d0.hex_07.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtDx_mem_dId
-- name    : GlobalTheory.CompanionTheory.Ar.Num.PtDx.mem_dId
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:34:40.60056+00:00
-- url     : https://prove2.me/theorems/d0077dec-b86d-5841-823b-f913e69e6736
-- title:
--   Pt Dx: mem d Id
-- statement:
--   The Pt Dx construction uses the mem d Id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MemFirstLatticeIff.lean#L83-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MemFirstLatticeIff.lean#L83-L95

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

theorem GlobalTheory.CompanionTheory.Ar.Num.PtDx.mem_dId (D : LieLatticeData C F n Sg r s) (p : ℕ) (χ : F → C) (i : Fin n) (c : C) :
    c ∈ D.dId RC p χ i ↔ ∃ l : Fin n → C,
      (∃ m ∈ D.M, ∀ x, (∑ j, l j * χ (x j)) - m x ∈ pInt (C := C) RC p) ∧
      (∀ j : Fin n, (j : ℕ) < (i : ℕ) → l j = 0) ∧ l i = c := by sorry
