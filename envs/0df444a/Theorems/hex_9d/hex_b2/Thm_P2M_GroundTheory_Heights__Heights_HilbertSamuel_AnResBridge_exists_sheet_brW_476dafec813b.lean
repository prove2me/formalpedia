-- Prove2me | Theorems.hex_9d.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_exists_sheet_brW_476dafec813b
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_exists_sheet_brW_476dafec813b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:17:26.131386+00:00
-- url     : https://prove2.me/theorems/9db2abc7-92ca-5fde-baae-939db0e65348
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge exists sheet br W 476dafec813b: P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge exists sheet br W 476dafec813b
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge exists sheet br W 476dafec813b construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel An Res Bridge exists sheet br W 476dafec813b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridgeSheet.lean#L21-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/AnResBridgeSheet.lean#L21-L175

import Mathlib
import Definitions.hex_cb.hex_ff.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeF
import Definitions.hex_a4.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeE
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_5a.hex_43.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeAnalytic
import Definitions.hex_22.hex_a1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AnResBridgeSheet
import Theorems.hex_fc.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_Geo_exists_sheet_brW

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel GroundTheory.Heights₂.Heights.HilbertSamuel.AnResBridge
open ReciprocityTheory.ChartRestriction.G.Geo
open MvPolynomial MeasureTheory ReciprocityTheory.AnForm.M Topology Filter
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {P J : Ideal (MRing ι)} {e : ℕ}
  (R : AnRes P J e) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ))

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_exists_sheet_brW_476dafec813b (L : Fin e → HermLine ι) (A : HermLine ι) (s : MRing ι)
    (hP : IsArithVar P (e + 1)) (hL : ∀ j, IsSmoothHerm (L j)) (hs : IsSectionOn P A s)
    (x : R.X) (hx : x ∉ brBad R Ψ) :
    ∃ γ : (Fin e → ℂ) → (Σ k, ι k) → ℂ, IsSheet P Ψ (brQ R Ψ x) (brW R Ψ x) γ ∧
      logNorm A s (γ (brQ R Ψ x)) * maDensity (fun j y' => pot L j (γ y')) (brQ R Ψ x) =
        logNorm A s (R.lift x x) * pushDens R.A (fun j => potOf R (L j)) (brQ R Ψ) x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«AnResBridge».«exists_sheet_brW» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResBridge_exists_sheet_brW_476dafec813b
