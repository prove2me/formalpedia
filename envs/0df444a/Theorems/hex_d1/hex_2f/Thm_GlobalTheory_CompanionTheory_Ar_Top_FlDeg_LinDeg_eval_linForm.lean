-- Prove2me | Theorems.hex_d1.hex_2f.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_LinDeg_eval_linForm
-- name    : GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg.eval_linForm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:06:03.884895+00:00
-- url     : https://prove2.me/theorems/d12fce8a-385f-5fe5-b697-44c8254b3638
-- title:
--   Lin Deg: eval lin Form
-- statement:
--   The Lin Deg construction uses the eval lin Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FieldIntersectionLinearDegreeOne.lean#L39-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FieldIntersectionLinearDegreeOne.lean#L39-L44

import Mathlib
import Definitions.hex_74.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_IsChainFirst
import Definitions.hex_48.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_InhDivCycleOfSuppEmpty
import Definitions.hex_8a.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_FieldIntersectionLinearDegreeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.FlDeg GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
variable {σ : Type*} [Fintype σ] {F : Type*} [Field F]
variable [DecidableEq σ]

theorem GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg.eval_linForm (l : (σ → F) →ₗ[F] F) (c : σ → F) :
    eval (fun q => l (Pi.single q 1)) (linForm c) = l c := by sorry
