-- Prove2me | Theorems.hex_7c.hex_96.Thm_GlobalTheory_CompanionTheory_TyFinAL_exists_rec
-- name    : GlobalTheory.CompanionTheory.TyFinAL.exists_rec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:24:39.001556+00:00
-- url     : https://prove2.me/theorems/7c96d92f-55f8-45de-a2f8-985a59b46e0c
-- title:
--   Ty Fin AL: exists rec
-- statement:
--   The Ty Fin AL construction uses the exists rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClauseAToL.lean#L48-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ClauseAToL.lean#L48-L67

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_66.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PatternGroupStatement
import Definitions.hex_17.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnRecursion
import Definitions.hex_bc.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RowToColumnReduction
import Definitions.hex_c7.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardJPat
import Definitions.hex_86.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClauseAToL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Ty.Fin
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFinAL
open ReciprocityTheory.Ty.Fin.Lq

theorem GlobalTheory.CompanionTheory.TyFinAL.exists_rec {K : Type} [Field K] [Fintype K] [DecidableEq K] (N : ℕ) (ψ₀ : AddChar K ℂ)
    (hψ : ψ₀ ≠ 1) (τ : FDRep ℂ (GL (Fin N) K)) :
    ∃ D n : ℕ → ℕ, (∀ i, wh (fun i j : Fin N => i < j) (cutE K N i) ψ₀ τ.character = D i) ∧
      (∀ k, wh (colPat N k) (cutE K N k) ψ₀ τ.character = n k) ∧
      ∀ k, k < N → (n k : ℝ) = D k + ((Fintype.card K : ℝ) - 1) *
        ∑ a ∈ Finset.range k, (n (k - 1 - a) : ℝ) := by sorry
