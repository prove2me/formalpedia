-- Prove2me | Theorems.hex_4b.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_I2_cab_main
-- name    : ReciprocityTheory.ChartRestriction.G.I2.cab_main
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T11:29:29.131154+00:00
-- url     : https://prove2.me/theorems/4b70c7a7-20df-434f-bea3-7e5b3059cef6
-- title:
--   I2: cab main
-- statement:
--   The I2 construction uses the cab main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ColAbelC.lean#L150-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/SquareIntegrability/ColAbelC.lean#L150-L187

import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
import Definitions.hex_a7.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ActEMemSpanOmega
import Definitions.hex_d7.hex_55.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelA
import Definitions.hex_6f.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelB
import Definitions.hex_45.hex_21.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ColAbelC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open NumberField Complex
noncomputable section
variable {E : Type} [Field E] [NumberField E] {X : PT E}

theorem ReciprocityTheory.ChartRestriction.G.I2.cab_main {I : Submodule ℤ (Vsp X.dim)} (hK : ∀ a ∈ IR I, ∀ b ∈ IR I, (Hf a b).im = 0)
    {c : ℕ} (σ : E →+* ℂ) {ξ : Vsp X.dim}
    (hξ : ∀ a ∈ I, Hf ξ a = 0) (β : EuclideanSpace ℂ (Fin (Col.gB (IR I))) → ℂ)
    (hβ : Differentiable ℂ β) {inst : DecidableEq (Fin (Col.gB (IR I)))}
    (hjet : ∀ α : Fin (Col.gB (IR I)) →₀ ℕ, α.degree ≤ c →
      polyDeriv (MvPolynomial.monomial α 1) (fun i => @EuclideanSpace.single _ ℂ _ inst i 1) β 0 =
        polyDeriv (MvPolynomial.monomial α 1) (fun i => @EuclideanSpace.single _ ℂ _ inst i 1)
          (fun t : EuclideanSpace ℂ (Fin (Col.gB (IR I))) =>
            MvPolynomial.eval (fun i => t i) (cabPoly (Col.wmap (IR I) ξ) c)) 0)
    (F0 : Vsp X.dim → ℂ) (hF0d : Differentiable ℂ F0)
    (hF0 : ∀ v, InPart σ v → F0 v = β (Col.wmap (IR I) v))
    (xs : Fin c → Vsp X.dim) (hxs : ∀ k, InPart σ (xs k)) :
    iteratedFDeriv ℂ c F0 0 xs = (c.factorial : ℂ) * ∏ k, Hf (xs k) ξ := by sorry
