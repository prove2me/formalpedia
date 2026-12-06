-- Prove2me | Theorems.hex_66.hex_76.Thm_GlobalTheory_HermLB_arMix_pair
-- name    : GlobalTheory.HermLB.arMix_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:03:23.808043+00:00
-- url     : https://prove2.me/theorems/66767a40-274d-5dce-9f3c-e4f39b0e5221
-- title:
--   Herm LB: ar Mix pair
-- statement:
--   The Herm LB construction uses the ar Mix pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsometricCombUnitOne.lean#L29-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsometricCombUnitOne.lean#L29-L48

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_7c.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometricCombUnitOne
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory.ArInt GlobalTheory.Cartier
open GlobalTheory GlobalTheory.HermLB
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} [IsIntegral X] [IsLocallyNoetherian X]

theorem GlobalTheory.HermLB.arMix_pair (HM : Published.ArMix) (hX : IsArithVar p 1) {L M : HermLB p}
    {Φ : MvPolynomial (Option Unit) ℝ →ₗ[ℝ] ℝ}
    (hΦ : IsArFun (fun o : Option Unit => o.elim L fun _ => M) 1 Φ) {h : X → ℝ} (H : M.IsArithHeight h)
    (r : L.B.ι → X.functionFieldˣ) (hr : IsRatSec L.B r) :
    M.ArchIntegrable L 1 hr ∧
      Φ (MvPolynomial.X none * MvPolynomial.X (some ())) =
        ∑ᶠ z, ((L.div hr).mult z : ℝ) * h z - M.archInt L 1 hr := by sorry
