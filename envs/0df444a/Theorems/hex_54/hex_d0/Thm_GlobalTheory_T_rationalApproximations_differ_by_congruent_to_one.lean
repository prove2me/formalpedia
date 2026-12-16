-- Prove2me | Theorems.hex_54.hex_d0.Thm_GlobalTheory_T_rationalApproximations_differ_by_congruent_to_one
-- name    : GlobalTheory.T.rationalApproximations_differ_by_congruent_to_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T17:13:59.140597+00:00
-- url     : https://prove2.me/theorems/54d053d0-5229-518b-8416-84a2f5932a0f
-- title:
--   T: rational Approximations differ by congruent to one
-- statement:
--   The T construction uses the rational Approximations differ by congruent to one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RationalApproximationsDifferByCongruentToOneStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/RationalApproximationsDifferByCongruentToOneStatement.lean#L8-L9

import Mathlib
import Definitions.hex_46.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RationalApproximationsDifferByCongruentToOne
import Mathlib
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_33.hex_39.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RationalApproximationsDifferByCongruentToOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker GlobalTheory.TwU
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rationalApproximations_differ_by_congruent_to_one : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ} (P : HeightOneSpectrum (𝓞 E)) (n : ℕ) (x : GL (Fin N) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) (g₁ g₂ : GL (Fin N) E), 0 < n → NearAt P n x g₁ → NearAt P n x g₂ → ∀ a b : Fin N, IntAt P ((((qOf P : ℕ) : E) ^ n)⁻¹ * (((g₁⁻¹ * g₂ : GL (Fin N) E) : Matrix (Fin N) (Fin N) E) - 1) a b) := by sorry
