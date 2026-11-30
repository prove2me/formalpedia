-- Prove2me | Theorems.hex_d1.hex_5a.Thm_GlobalTheory_CompanionTheory_TyFin_ColRecProof_wh_term
-- name    : GlobalTheory.CompanionTheory.TyFin.ColRecProof.wh_term
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:26:27.679006+00:00
-- url     : https://prove2.me/theorems/d15a2f20-003f-5bee-a7be-5576906ab8b4
-- title:
--   Col Rec Proof: wh term
-- statement:
--   The Col Rec Proof construction uses the wh term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnRecursion.lean#L462-L510
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ColumnRecursion.lean#L462-L510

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

theorem GlobalTheory.CompanionTheory.TyFin.ColRecProof.wh_term {N k a : ℕ} (ha : a < k) (hk : k < N) {t : K} (ht : t ≠ 0) (ψ₀ : AddChar K ℂ)
    (χ : GL (Fin N) K → ℂ) (hψ : ψ₀ ≠ 1) (hχ : ∀ x g, χ (x * g * x⁻¹) = χ g) :
    wh (Dp N k (a + 1))
        (fun i j => cutE K N k i j + if i = ⟨a, ha.trans hk⟩ ∧ j = ⟨k, hk⟩ then t else 0) ψ₀ χ =
      wh (rowPat N k a) (rowE K N k a) ψ₀ χ := by sorry
