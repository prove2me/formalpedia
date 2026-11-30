-- Prove2me | Theorems.hex_4b.hex_ce.Thm_GlobalTheory_CompanionTheory_TyFin_ColRecProof_wh_fourier
-- name    : GlobalTheory.CompanionTheory.TyFin.ColRecProof.wh_fourier
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:26:35.403518+00:00
-- url     : https://prove2.me/theorems/4bce5276-6ddb-56e6-a4ee-437ab48702a5
-- title:
--   Col Rec Proof: wh fourier
-- statement:
--   The Col Rec Proof construction uses the wh fourier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnRecursion.lean#L75-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnRecursion.lean#L75-L117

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

theorem GlobalTheory.CompanionTheory.TyFin.ColRecProof.wh_fourier {ι : Type} [Fintype ι] [DecidableEq ι] {Φ Φ' : ι → ι → Prop} {p q : ι}
    (hΦ : IsPat Φ) (hΦ' : IsPat Φ') (hiff : ∀ i j, Φ' i j ↔ Φ i j ∧ ¬ (i = p ∧ j = q)) (hpq : Φ p q)
    (E : ι → ι → K) (ψ₀ : AddChar K ℂ) (χ : GL ι K → ℂ) (hψ : ψ₀ ≠ 1) :
    wh Φ' E ψ₀ χ = ∑ t : K, wh Φ (fun i j => E i j + if i = p ∧ j = q then t else 0) ψ₀ χ := by sorry
