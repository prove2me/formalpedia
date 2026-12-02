-- Prove2me | Theorems.hex_ae.hex_19.Thm_Formalism_L2_Pj_I2FramePointLemmas_contDiffAt_of_diff
-- name    : Formalism.L2.Pj.I2FramePointLemmas.contDiffAt_of_diff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T12:40:30.297348+00:00
-- url     : https://prove2.me/theorems/ae1955f4-da9d-50ba-a1c2-cb6013f90f9f
-- title:
--   I2 Frame Point Lemmas: cont Diff At of diff
-- statement:
--   The I2 Frame Point Lemmas construction uses the cont Diff At of diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ContDiffAtOfDiff.lean#L40-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ContDiffAtOfDiff.lean#L40-L52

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

theorem Formalism.L2.Pj.I2FramePointLemmas.contDiffAt_of_diff {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {F : W → ℂ} (hF : Differentiable ℂ F) (x : W) : ContDiffAt ℂ ω F x := by sorry
