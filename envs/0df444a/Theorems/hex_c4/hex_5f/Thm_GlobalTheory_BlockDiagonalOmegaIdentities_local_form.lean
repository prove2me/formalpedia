-- Prove2me | Theorems.hex_c4.hex_5f.Thm_GlobalTheory_BlockDiagonalOmegaIdentities_local_form
-- name    : GlobalTheory.BlockDiagonalOmegaIdentities.local_form
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:44:51.257004+00:00
-- url     : https://prove2.me/theorems/c45f64e4-7154-5268-a558-1b3b770b887e
-- title:
--   Block Diagonal Omega Identities: local form
-- statement:
--   The Block Diagonal Omega Identities construction uses the local form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusReciprocityUnitary.lean#L174-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusReciprocityUnitary.lean#L174-L207

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_a9.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatBoxDecomposition
import Definitions.hex_be.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenStabilizerSchwartzBruhat
import Definitions.hex_2b.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinearChangeOfVariablesLocalFieldMatrix
import Definitions.hex_1f.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusReciprocityUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.WeilM GlobalTheory.SplitFlip GlobalTheory.RankCoinv MeasureTheory ValuativeRel
open scoped Matrix
open GlobalTheory GlobalTheory.BlockDiagonalOmegaIdentities
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.BlockDiagonalOmegaIdentities.local_form (a b : ℕ) (ν β : kˣ →* ℂˣ) (hβ : GlobalTheory.SmGL.IsSmoothChar β)
    (Bf : SB (Matrix (Fin a) (Fin (a + b)) k) →ₗ[ℂ] SB (Matrix (Fin a) (Fin (a + b)) k) →ₗ⋆[ℂ] ℂ)
    (hh : ∀ (h : GL (Fin (a + b)) k) (Ψ₁ Ψ₁' Ψ₂ Ψ₂' : SB (Matrix (Fin a) (Fin (a + b)) k)),
        Ψ₁'.1 = omA ν β 1 h Ψ₁.1 → Ψ₂'.1 = omA ν β 1 h Ψ₂.1 → Bf Ψ₁' Ψ₂' = Bf Ψ₁ Ψ₂)
    [MeasurableSpace (Matrix (Fin a) (Fin (a + b)) k)] [BorelSpace (Matrix (Fin a) (Fin (a + b)) k)]
    (μ : Measure (Matrix (Fin a) (Fin (a + b)) k)) [μ.IsAddHaarMeasure]
    (Ψ₂ : SB (Matrix (Fin a) (Fin (a + b)) k)) :
    ∃ U ∈ nhds (GlobalTheory.SplitFlip.X0 k (finSumFinEquiv : Fin a ⊕ Fin b ≃ Fin (a + b))), ∃ c : ℂ,
      ∀ Ψ₁ : SB (Matrix (Fin a) (Fin (a + b)) k), (∀ Y ∉ U, Ψ₁.1 Y = 0) →
        Bf Ψ₁ Ψ₂ = (∫ X, Ψ₁.1 X ∂μ) * c := by sorry
