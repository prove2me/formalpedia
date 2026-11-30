-- Prove2me | Theorems.hex_79.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_Flat_exists_valuationSubring_of_padicEmbedding
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.exists_valuationSubring_of_padicEmbedding
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:50:22.346134+00:00
-- url     : https://prove2.me/theorems/79888c07-1338-5bc1-bedc-9aeba8d55f58
-- title:
--   Flat: exists valuation Subring of padic Embedding
-- statement:
--   The Flat construction uses the exists valuation Subring of padic Embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PadicEmbeddingValuationSubring.lean#L11-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/PadicEmbeddingValuationSubring.lean#L11-L92

import Mathlib
import Definitions.hex_a6.hex_f8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ThmFlatA
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_c1.hex_77.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FinConstFor
import Definitions.hex_4e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PadicEmbeddingValuationSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem GlobalTheory.CompanionTheory.Ar.Flat.exists_valuationSubring_of_padicEmbedding :
    ∀ (F : IntermediateField ℚ ℂ) (p : Nat.Primes) (κ : F →+* ℂ_[p]),
      ∃ W : ValuationSubring ℂ, ((p : ℕ) : ℂ) ∈ W.nonunits ∧
        ∀ x : F, ‖κ x‖ ≤ 1 ↔ (x : ℂ) ∈ W := by sorry
