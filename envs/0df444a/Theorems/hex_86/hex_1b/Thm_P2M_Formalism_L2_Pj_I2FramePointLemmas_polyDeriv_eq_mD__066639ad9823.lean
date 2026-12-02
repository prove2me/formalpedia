-- Prove2me | Theorems.hex_86.hex_1b.Thm_P2M_Formalism_L2_Pj_I2FramePointLemmas_polyDeriv_eq_mD__066639ad9823
-- name    : P2M_Formalism_L2_Pj_I2FramePointLemmas_polyDeriv_eq_mD__066639ad9823
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T12:40:05.42746+00:00
-- url     : https://prove2.me/theorems/861b2096-4d7a-51d8-be4b-d04b49ed496c
-- title:
--   P2 M Formalism L2 Pj I2 Frame Point Lemmas poly Deriv eq m D  066639ad9823: P2 M Formalism L2 Pj I2 Frame Point Lemmas poly Deriv eq m D  066639ad9823
-- statement:
--   The P2 M Formalism L2 Pj I2 Frame Point Lemmas poly Deriv eq m D  066639ad9823 construction uses the P2 M Formalism L2 Pj I2 Frame Point Lemmas poly Deriv eq m D  066639ad9823 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ContDiffAtOfDiff.lean#L16-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ContDiffAtOfDiff.lean#L16-L29

import Definitions.hex_d2.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyHolds
import Definitions.hex_0d.hex_06.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ContDiffOfDifferentiableFd
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_a0.hex_1f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ContDiffAtOfDiff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.I2FramePointLemmas
open ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.PullbackSections NumberField
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem P2M_Formalism_L2_Pj_I2FramePointLemmas_polyDeriv_eq_mD__066639ad9823 {θ : V → ℂ} {x : V} (hθ : ContDiffAt ℂ ω θ x) {ι : Type} (P : MvPolynomial ι ℂ)
    (u : ι → V) :
    polyDeriv P u θ x = ∑ m ∈ P.support, P.coeff m * mD θ x ((Finsupp.toMultiset m).map u) := by sorry

alias «Formalism».«L2».«Pj».«I2FramePointLemmas».«polyDeriv_eq_mD'» := P2M_Formalism_L2_Pj_I2FramePointLemmas_polyDeriv_eq_mD__066639ad9823
