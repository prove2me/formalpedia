-- Prove2me | Theorems.hex_aa.hex_54.Thm_PositivityTheory_RgUd_T_Nil_Asm_four_prod
-- name    : PositivityTheory.RgUd.T.Nil.Asm.four_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:28:09.21767+00:00
-- url     : https://prove2.me/theorems/aa54f358-8ab3-54f2-b779-6cde6b2e913d
-- title:
--   Asm: four prod
-- statement:
--   The Asm construction uses the four prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/NilpotentHypotheses/ContinuousLin.lean#L205-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/NilpotentHypotheses/ContinuousLin.lean#L205-L229

import Definitions.hex_fa.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_NilpotentHypotheses_PiZLin
import Definitions.hex_6c.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_NilpotentHypotheses_ContinuousLin
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Asm
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {k}
variable [CharZero k]

theorem PositivityTheory.RgUd.T.Nil.Asm.four_prod {n : ℕ} (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)) (hZ : CR Z)
    (𝓕 : ((Sp k n → ℂ) →ₗ[ℂ] ℂ) →ₗ[ℂ] ((Sp k n → ℂ) →ₗ[ℂ] ℂ))
    (hF0 : ∀ ξ, Supp ξ (Bz Z ×ˢ Set.univ) → Supp (𝓕 ξ) (Bz Z ×ˢ Set.univ))
    (hF6 : ∀ ξ, (∀ f ∈ supportedIn (Set.univ : Set (Sp k n)), ξ f = 0) →
        ∀ f ∈ supportedIn (Set.univ : Set (Sp k n)), 𝓕 ξ f = 0)
    (hF5 : ∀ (t : kˣ) ξ, Supp ξ (Bz Z ×ˢ Set.univ) → ∀ f ∈ supportedIn (Set.univ : Set (Sp k n)),
        𝓕 (pull Z t ξ) f = ((((nabs k t)⁻¹ ^ dB0 Z : ℝ)) : ℂ) * pull Z t⁻¹ (𝓕 ξ) f)
    (t : kˣ) (a : List ℝ) (ξ : (Sp k n → ℂ) →ₗ[ℂ] ℂ) (hξ : Supp ξ (Bz Z ×ˢ Set.univ)) :
    ∀ f ∈ supportedIn (Set.univ : Set (Sp k n)),
    𝓕 (((a.map fun x => ((((nabs k t)⁻¹ : ℝ) ^ (dB0 Z : ℝ) : ℝ) : ℂ) • pull Z t⁻¹ -
        (((((nabs k t)⁻¹ : ℝ) ^ x : ℝ)) : ℂ) • LinearMap.id).prod : Module.End ℂ ((Sp k n → ℂ) →ₗ[ℂ] ℂ)) ξ) f =
      ((a.map fun x => pull Z t - (((((nabs k t)⁻¹ : ℝ) ^ x : ℝ)) : ℂ) • LinearMap.id).prod :
        Module.End ℂ ((Sp k n → ℂ) →ₗ[ℂ] ℂ)) (𝓕 ξ) f := by sorry
