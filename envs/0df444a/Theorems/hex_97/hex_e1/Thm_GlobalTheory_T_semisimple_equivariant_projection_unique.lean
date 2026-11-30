-- Prove2me | Theorems.hex_97.hex_e1.Thm_GlobalTheory_T_semisimple_equivariant_projection_unique
-- name    : GlobalTheory.T.semisimple_equivariant_projection_unique
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:30:42.181702+00:00
-- url     : https://prove2.me/theorems/97e11dbb-a903-5fed-9060-2be47d4cc125
-- title:
--   T: semisimple equivariant projection unique
-- statement:
--   The T construction uses the semisimple equivariant projection unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemisimpleEquivariantProjectionUniqueStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemisimpleEquivariantProjectionUniqueStatement.lean#L7-L8

import Mathlib
import Definitions.hex_ec.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemisimpleEquivariantProjectionUnique
import Mathlib
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToEndDApply
import Definitions.hex_3b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemisimpleEquivariantProjectionUniqueStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LocFinIso
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.semisimple_equivariant_projection_unique : ∀ (G : Type) [Group G] (K : Set G) (V : Type) [AddCommGroup V] [Module ℂ V] (ρ : G →* Module.End ℂ V) (D : Submodule ℂ V) (h1 : (1 : G) ∈ K) (hmul : ∀ k ∈ K, ∀ k' ∈ K, k * k' ∈ K) (hst : ∀ k ∈ K, ∀ x ∈ D, ρ k x ∈ D), IsSemisimpleModule (MonoidAlgebra ℂ (subK K h1 hmul)) (repD ρ D K h1 hmul hst).asModule → ∀ (P : (repD ρ D K h1 hmul hst).asModule →ₗ[MonoidAlgebra ℂ (subK K h1 hmul)] (repD ρ D K h1 hmul hst).asModule), (∀ v, P (P v) = P v) → (∀ g : (repD ρ D K h1 hmul hst).asModule →ₗ[MonoidAlgebra ℂ (subK K h1 hmul)] (repD ρ D K h1 hmul hst).asModule, ∀ v, P (g v) = g (P v)) → ∀ (m : ℕ) (b : Fin m → V) (A : G → Matrix (Fin m) (Fin m) ℂ) (hbD : ∀ i, b i ∈ D), LinearIndependent ℂ b → (∀ k ∈ K, ∀ j, ρ k (b j) = ∑ i, A k i j • b i) → (∀ k ∈ K, A k ∈ Matrix.unitaryGroup (Fin m) ℂ) → ∃ Pm : Matrix (Fin m) (Fin m) ℂ, (∀ j, ((toEndD ρ D K h1 hmul hst P ⟨b j, hbD j⟩ : D) : V) = ∑ i, Pm i j • b i) ∧ star Pm = Pm := by sorry
