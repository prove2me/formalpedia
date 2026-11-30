-- Prove2me | Theorems.hex_86.hex_91.Thm_P2M_GroundTheory_Heights__Heights_exists_algHom_rootsOfUnity_ne_zero_5a631dbb7817
-- name    : P2M_GroundTheory_Heights__Heights_exists_algHom_rootsOfUnity_ne_zero_5a631dbb7817
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:55:48.277729+00:00
-- url     : https://prove2.me/theorems/86918c8c-71b4-5938-ad58-f4e2f79e1309
-- title:
--   P2 M Ground Theory Heights  Heights exists alg Hom roots Of Unity ne zero 5a631dbb7817: P2 M Ground Theory Heights  Heights exists alg Hom roots Of Unity ne zero 5a631dbb7817
-- statement:
--   The P2 M Ground Theory Heights  Heights exists alg Hom roots Of Unity ne zero 5a631dbb7817 construction uses the P2 M Ground Theory Heights  Heights exists alg Hom roots Of Unity ne zero 5a631dbb7817 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/DenseLift.lean#L40-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/DenseLift.lean#L40-L100

import Mathlib
import Definitions.hex_19.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_DenseLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial

theorem P2M_GroundTheory_Heights__Heights_exists_algHom_rootsOfUnity_ne_zero_5a631dbb7817 {B : Type*} [CommRing B] [IsDomain B] [Algebra ℚ B]
    {s : ℕ} (g0 : MvPolynomial (Fin s) ℚ →ₐ[ℚ] B) (hinj : Function.Injective g0)
    (hint : g0.IsIntegral) {g : B} (hg : g ≠ 0) :
    ∃ ψ : B →ₐ[ℚ] AlgebraicClosure ℚ, ψ g ≠ 0 ∧
      ∀ j, ∃ N : ℕ, 0 < N ∧ ψ (g0 (MvPolynomial.X j)) ^ N = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«exists_algHom_rootsOfUnity_ne_zero» := P2M_GroundTheory_Heights__Heights_exists_algHom_rootsOfUnity_ne_zero_5a631dbb7817
