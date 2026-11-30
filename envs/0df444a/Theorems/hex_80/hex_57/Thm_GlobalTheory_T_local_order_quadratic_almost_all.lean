-- Prove2me | Theorems.hex_80.hex_57.Thm_GlobalTheory_T_local_order_quadratic_almost_all
-- name    : GlobalTheory.T.local_order_quadratic_almost_all
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T12:38:38.267126+00:00
-- url     : https://prove2.me/theorems/8057d9ac-d0c2-416a-baae-1d2ffa3844e9
-- title:
--   T: local order quadratic almost all
-- statement:
--   The T construction uses the local order quadratic almost all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalOrderQuadraticAlmostAllStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalOrderQuadraticAlmostAllStatement.lean#L7-L8

import Mathlib
import Definitions.hex_15.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalOrderQuadraticAlmostAll
import Definitions.hex_29.hex_85.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LatticeGramScalarAlmostAll
import Definitions.hex_0a.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalOrderQuadraticAlmostAllStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.local_order_quadratic_almost_all : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (d : ℕ) (b : Module.Basis (Fin d) F E), ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite, ∀ O : Subring (Fv F v ⊗[F] E), (∀ y, y ∈ O ↔ ∀ k, (Algebra.TensorProduct.basis (Fv F v) b).repr y k ∈ v.adicCompletionIntegers F) → ∃ (ι : v.adicCompletionIntegers F →+* O) (δ : O) (D : v.adicCompletionIntegers F), (δ * δ = ι D) ∧ (∀ y : O, ∃ p q : v.adicCompletionIntegers F, y = ι p + ι q * δ) ∧ (∀ p q : v.adicCompletionIntegers F, ι p + ι q * δ = 0 → p = 0 ∧ q = 0) ∧ IsUnit D ∧ IsUnit (2 : v.adicCompletionIntegers F) := by sorry
