-- Prove2me | Theorems.hex_aa.hex_e7.Thm_Formalism_L2_Pj_I2FramePointLemmas_polyDeriv_rename
-- name    : Formalism.L2.Pj.I2FramePointLemmas.polyDeriv_rename
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T12:40:32.698861+00:00
-- url     : https://prove2.me/theorems/aae772d6-f054-5d4c-b948-a4f61b62592a
-- title:
--   I2 Frame Point Lemmas: poly Deriv rename
-- statement:
--   The I2 Frame Point Lemmas construction uses the poly Deriv rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ContDiffAtOfDiff.lean#L31-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ContDiffAtOfDiff.lean#L31-L38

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

theorem Formalism.L2.Pj.I2FramePointLemmas.polyDeriv_rename {θ : V → ℂ} {x : V} (hθ : ContDiffAt ℂ ω θ x) {ι κ : Type} (ρ : ι → κ)
    (hρ : Function.Injective ρ) (P : MvPolynomial ι ℂ) (v : κ → V) :
    polyDeriv (MvPolynomial.rename ρ P) v θ x = polyDeriv P (v ∘ ρ) θ x := by sorry
