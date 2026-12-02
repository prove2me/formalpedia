-- Prove2me | Theorems.hex_cd.hex_bd.Thm_UpperTheory_V_Pa_locLemma
-- name    : UpperTheory.V.Pa.locLemma
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:15:22.737207+00:00
-- url     : https://prove2.me/theorems/cdbd8923-be5b-58f1-8bf1-bd26f9f23a58
-- title:
--   Pa: loc Lemma
-- statement:
--   The Pa construction uses the loc Lemma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SelmerScaling/LocLemma.lean#L225-L356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/SelmerScaling/LocLemma.lean#L225-L356

import Definitions.hex_ab.hex_00.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_EpC
import Definitions.hex_97.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_LagTriangular
import Definitions.hex_a1.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_LagMap
import Definitions.hex_da.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_OrdExt
import Definitions.hex_b2.hex_c8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_TriProdZero
import Definitions.hex_28.hex_5a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_TriDiag
import Definitions.hex_99.hex_c4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_SelmerScaling_LocLemma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.AlgebraTools UpperTheory.V.Pa

theorem UpperTheory.V.Pa.locLemma :
    ∀ (F R H : Type) [Field F] [Infinite F] [CommRing R] [Algebra F R] [Group H] (n : ℕ) (e : R →ₐ[F] F) (I : Ideal R) (E : Subalgebra F (Matrix (Fin n) (Fin n) R)) (ρ₀ ρ₁ : H →* Matrix (Fin n) (Fin n) R) (ψ₀ ψ₁ : Fin n → H →* R) (w wi : Matrix (Fin n) (Fin n) R), (∀ a, e a = 0 → IsNilpotent a) → I * I = ⊥ → w * wi = 1 → wi * w = 1 → (∀ g, (∀ i j, j < i → (wi * ρ₀ g * w) i j = 0) ∧ ∀ i, (wi * ρ₀ g * w) i i = ψ₀ i g) → (∀ g i j, ρ₁ g i j - ρ₀ g i j ∈ I) → (∀ i g, ψ₁ i g - ψ₀ i g ∈ I) → (∀ i j, i ≠ j → ∃ g, e (ψ₀ i g) ≠ e (ψ₀ j g)) → (∀ g : Fin n → H, (List.ofFn fun i => ρ₁ (g i) - algebraMap R (Matrix (Fin n) (Fin n) R) (ψ₁ i (g i))).prod = 0) → (∀ g, ρ₀ g ∈ E ∧ ρ₁ g ∈ E) → (∀ i g, algebraMap R (Matrix (Fin n) (Fin n) R) (ψ₀ i g) ∈ E ∧ algebraMap R (Matrix (Fin n) (Fin n) R) (ψ₁ i g) ∈ E) → ∃ Y ∈ E, (∀ i j, Y i j ∈ I) ∧ ∀ g, (∀ i j, j < i → (wi * ((ρ₁ g * ρ₀ g⁻¹ - 1) - (ρ₀ g * Y * ρ₀ g⁻¹ - Y)) * w) i j = 0) ∧ ∀ i, (wi * ((ρ₁ g * ρ₀ g⁻¹ - 1) - (ρ₀ g * Y * ρ₀ g⁻¹ - Y)) * w) i i * ψ₀ i g = ψ₁ i g - ψ₀ i g := by sorry
