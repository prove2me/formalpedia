-- Prove2me | Theorems.hex_a3.hex_d0.Thm_GlobalTheory_MoritaLocal_morita_local
-- name    : GlobalTheory.MoritaLocal.morita_local
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:18:14.63116+00:00
-- url     : https://prove2.me/theorems/a3d0c191-7d42-58bc-b32a-f0bd86317297
-- title:
--   Morita Local: morita local
-- statement:
--   The Morita Local construction uses the morita local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MoritaNonemptyEquivOfLocalQuotientMatrix.lean#L94-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MoritaNonemptyEquivOfLocalQuotientMatrix.lean#L94-L137

import Mathlib
import Definitions.hex_80.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopIffDense
import Definitions.hex_43.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoritaNonemptyEquivOfLocalQuotientMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MoritaLocal
open GlobalTheory.Morita

theorem GlobalTheory.MoritaLocal.morita_local : ∀ (R : Type) [CommRing R] (I : Ideal R), IsLocalRing (R ⧸ I) → ∀ (m k : ℕ), 0 < m →
    ∀ (O : Type) [Ring O] [Algebra R O] (φ : O →ₐ[R] Matrix (Fin m) (Fin m) (R ⧸ I)), Function.Surjective φ →
    (∀ b, φ b = 0 → b ∈ I • (⊤ : Submodule R O)) →
    ∀ (M N : Type) [AddCommGroup M] [Module O M] [Module R M] [IsScalarTower R O M]
      [AddCommGroup N] [Module O N] [Module R N] [IsScalarTower R O N],
    (M ≃ₗ[R] (Fin (m * k) → R ⧸ I)) → (N ≃ₗ[R] (Fin (m * k) → R ⧸ I)) → Nonempty (M ≃ₗ[O] N) := by sorry
