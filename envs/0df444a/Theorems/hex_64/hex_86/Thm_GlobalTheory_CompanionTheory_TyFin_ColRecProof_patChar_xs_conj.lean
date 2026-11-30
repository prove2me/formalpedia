-- Prove2me | Theorems.hex_64.hex_86.Thm_GlobalTheory_CompanionTheory_TyFin_ColRecProof_patChar_xs_conj
-- name    : GlobalTheory.CompanionTheory.TyFin.ColRecProof.patChar_xs_conj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T22:26:27.691796+00:00
-- url     : https://prove2.me/theorems/6486d2d5-e361-5927-907a-669c5397a728
-- title:
--   Col Rec Proof: pat Char xs conj
-- statement:
--   The Col Rec Proof construction uses the pat Char xs conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnRecursion.lean#L285-L353
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnRecursion.lean#L285-L353

import Mathlib
import Definitions.hex_d8.hex_35.Def_Development_WeilBound_CoreStatements_FiniteTypeHarishChandra_SupportExistsAll
import Definitions.hex_9c.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PatternGroupStatementStatement
import Definitions.hex_95.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerSymmetryStatement
import Definitions.hex_a3.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootExchangeStatement
import Definitions.hex_17.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColumnRecursion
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TyFin
open GlobalTheory.CompanionTheory.TyFin.ColRecProof
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem GlobalTheory.CompanionTheory.TyFin.ColRecProof.patChar_xs_conj {N k a : ℕ} (hb : a + 1 < k) (p b q : Fin N) (hpv : (p : ℕ) = a)
    (hbv : (b : ℕ) = a + 1) (hqv : (q : ℕ) = k) (hbk : b ≠ q) {t : K} (ht : t ≠ 0) (ψ₀ : AddChar K ℂ)
    (u : GL (Fin N) K) (hlow : ∀ i j : Fin N, (j : ℕ) < i → (u : Matrix (Fin N) (Fin N) K) i j = 0) :
    patChar (Ea N k a t) ψ₀ (xs b q hbk (-t⁻¹) * u * (xs b q hbk (-t⁻¹))⁻¹) =
    patChar (fun i j => cutE K N k i j + if i = p ∧ j = q then t else 0) ψ₀ u := by sorry
