-- Prove2me | Theorems.hex_a5.hex_0b.Thm_GlobalTheory_T_exists_idempotent_finiteRank_adjoint_cuspidal
-- name    : GlobalTheory.T.exists_idempotent_finiteRank_adjoint_cuspidal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T17:48:24.874258+00:00
-- url     : https://prove2.me/theorems/a50beefa-3ce5-52ce-b06d-97bfd679e6c6
-- title:
--   T: exists idempotent finite Rank adjoint cuspidal
-- statement:
--   The T construction uses the exists idempotent finite Rank adjoint cuspidal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIdempotentFiniteRankAdjointCuspidalStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsIdempotentFiniteRankAdjointCuspidalStatement.lean#L8-L9

import Mathlib
import Definitions.hex_3a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIdempotentFiniteRankAdjointCuspidal
import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_a3.hex_4c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsSpanFormsNeBot_6dc011777b75f87a
import Definitions.hex_2b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIdempotentFiniteRankAdjointCuspidalStatement
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_idempotent_finiteRank_adjoint_cuspidal : GlobalTheory.Published.AutomorphicFormsFiniteGL → ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (a : ℕ) (π : CuspSub L a), ∃ P : Module.End ℂ π.V, P ≠ 0 ∧ P ∘ₗ P = P ∧ FiniteDimensional ℂ (LinearMap.range P) ∧ ∀ s : Op L a → Op L a, (s = invTOp ∨ s = conjOp) → ∀ B : π.V →ₗ[ℂ] π.V →ₗ[ℂ] ℂ, (∀ φ, (∀ ψ, B φ ψ = 0) → φ = 0) → (∀ ψ, (∀ φ, B φ ψ = 0) → ψ = 0) → (∀ k φ ψ, B (π.op (.fin k) φ) (π.op (s (.fin k)) ψ) = B φ ψ) → (∀ k φ ψ, B (π.op (.cpt k) φ) (π.op (s (.cpt k)) ψ) = B φ ψ) → (∀ X φ ψ, B (π.op (.lie X) φ) ψ + B φ (π.op (s (.lie X)) ψ) = 0) → ∃ P' : Module.End ℂ π.V, ∀ φ ψ, B (P φ) ψ = B φ (P' ψ) := by sorry
