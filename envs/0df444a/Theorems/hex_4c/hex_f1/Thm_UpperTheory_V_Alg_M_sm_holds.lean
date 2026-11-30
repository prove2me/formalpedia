-- Prove2me | Theorems.hex_4c.hex_f1.Thm_UpperTheory_V_Alg_M_sm_holds
-- name    : UpperTheory.V.Alg.M.sm_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:36:05.112992+00:00
-- url     : https://prove2.me/theorems/4cf15a6c-b117-514d-97c0-3bcec8c7b174
-- title:
--   M: sm holds
-- statement:
--   The M construction uses the sm holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GradedModulesLength/SmHolds.lean#L55-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebra/GradedModulesLength/SmHolds.lean#L55-L112

import Definitions.hex_dc.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_ToDegInjective
import Definitions.hex_d6.hex_f9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_GradedModulesLength_SmHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Filter Formalism.MainNotions.V.Pf.V2.Calc UpperTheory.V.Alg UpperTheory.V.Alg.M

theorem UpperTheory.V.Alg.M.sm_holds :
    ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (A : Type) [CommRing A] [Algebra O A]
      (𝒜 : ℤ → Submodule O A) (x : A →ₐ[O] O), (∀ f ∈ 𝒜 (-1), x f = 0) → ∀ (r : ℕ) (F : Fin (r + 1) → A), (∀ i, F i ∈ 𝒜 (-1)) →
      Module.Finite O (cotLat x 𝒜 (-1)) → Module.finrank O (cotLat x 𝒜 (-1)) = r → SpansCot x 𝒜 (-1) F →
      ∀ ϖ : O, Irreducible ϖ → ∃ (F' : Fin (r + 1) → A) (y : Fin r → A) (c : Fin r → ℕ),
        Submodule.span O (Set.range F') = Submodule.span O (Set.range F) ∧
        (∀ i, y i ∈ 𝒜 (-1) ∧ F' i.castSucc - ϖ ^ c i • y i ∈ satSq x) ∧ F' (Fin.last r) ∈ satSq x ∧
        cotLen x 𝒜 (-1) F = ((∑ i, c i : ℕ) : ℕ∞) := by sorry
