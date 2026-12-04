-- Prove2me | Theorems.hex_8a.hex_a2.Thm_GlobalTheory_T_exists_types_idempotent_coefficients
-- name    : GlobalTheory.T.exists_types_idempotent_coefficients
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:14:16.07518+00:00
-- url     : https://prove2.me/theorems/8aa2da50-b89c-5aee-b3da-6d162beaf936
-- title:
--   T: exists types idempotent coefficients
-- statement:
--   The T construction uses the exists types idempotent coefficients property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTypesIdempotentCoefficientsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsTypesIdempotentCoefficientsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_0f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficients
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_77.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTypesIdempotentCoefficientsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_types_idempotent_coefficients : ∀ (B : Base) (C : Cols B) (W : RowsRest B C) (χ : Chi B.toPre) (nd : NData B.R B.host W.what₂) (A : NAut nd), IsEmpty nd.Loc → HasChi nd χ → (∀ k w (p : A.LP w), A.items₂ k w p = (X - 1) ^ A.lpDim p) → (∀ w (p : A.LP w) σ, A.inePol p σ = (X - 1) ^ A.lpDim p) → (GoodChi B.toPre χ ∨ ((∀ μ, W.eOp μ = 0) ∧ ∀ μ j, W.eMt μ j = 0)) → ∃ T : NTypes A, T.IdempotentMatchesAction ∧ ∀ x, ∃ y : ↥B.LL0, B.embLL (y : B.LL) = T.e0.coeff x := by sorry
