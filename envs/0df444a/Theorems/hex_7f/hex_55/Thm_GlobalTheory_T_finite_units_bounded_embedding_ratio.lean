-- Prove2me | Theorems.hex_7f.hex_55.Thm_GlobalTheory_T_finite_units_bounded_embedding_ratio
-- name    : GlobalTheory.T.finite_units_bounded_embedding_ratio
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:33:48.77293+00:00
-- url     : https://prove2.me/theorems/7f55f52c-c591-5470-91c9-67c61542e5c7
-- title:
--   T: finite units bounded embedding ratio
-- statement:
--   The T construction uses the finite units bounded embedding ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FiniteUnitsBoundedEmbeddingRatioStatement.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/FiniteUnitsBoundedEmbeddingRatioStatement.lean#L8-L10

import Mathlib
import Definitions.hex_29.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteUnitsBoundedEmbeddingRatio
import Definitions.hex_62.hex_93.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelKlingenDeligneRibet_b182086b22504cac
import Definitions.hex_9c.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AbelContinuation
import Definitions.hex_35.hex_78.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CongSubgroup
import Definitions.hex_dc.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteUnitsBoundedEmbeddingRatioStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem GlobalTheory.CompanionTheory.Hypotheses₂.Shintani GlobalTheory.CompanionTheory.Hypotheses₂.Shintani.Cones
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_units_bounded_embedding_ratio : ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (R : ℝ),
    {u : (𝓞 F)ˣ | TotPos F ((u : 𝓞 F) : F) ∧ ∀ σ τ : F →+* ℝ, σ ((u : 𝓞 F) : F) ≤ R * τ ((u : 𝓞 F) : F)}.Finite := by sorry
