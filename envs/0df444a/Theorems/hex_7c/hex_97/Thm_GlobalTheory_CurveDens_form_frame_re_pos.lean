-- Prove2me | Theorems.hex_7c.hex_97.Thm_GlobalTheory_CurveDens_form_frame_re_pos
-- name    : GlobalTheory.CurveDens.form_frame_re_pos
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:30:08.533875+00:00
-- url     : https://prove2.me/theorems/7c9788b2-0661-5a36-9726-2881c1d106d3
-- title:
--   Curve Dens: form frame re pos
-- statement:
--   The Curve Dens construction uses the form frame re pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinePairExtensionCosSqBound.lean#L42-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinePairExtensionCosSqBound.lean#L42-L51

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_57.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAngleFormReEqStatement
import Definitions.hex_24.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsC1DensityForLinePairStatement
import Definitions.hex_5b.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartwiseC1DensityOfCompatibleStatement
import Definitions.hex_38.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormDbarQuotientFormBoundStatement
import Definitions.hex_59.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernDensDetWeightEqNegLeviLog
import Definitions.hex_96.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinePairExtensionCosSqBound
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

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
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open scoped ComplexOrder ContDiff
open GlobalTheory GlobalTheory.CurveDens
open GlobalTheory.Twist (resM)

theorem GlobalTheory.CurveDens.form_frame_re_pos {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {σ : k →+* ℂ}
    {L : X.Modules} (g : Met p σ L 1) {U : X.Opens} {t : Γ(L, U)}
    (ht : IsFrame (fun _ : Fin 1 => t)) {y : CxPts p σ} (hy : y ∈ ptsIn p σ U) :
    0 < (g.form t t y).re := by sorry
