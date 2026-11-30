-- Prove2me | Theorems.hex_88.hex_9e.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_LinDeg_finrank_quot_succ
-- name    : GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg.finrank_quot_succ
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:06:00.82658+00:00
-- url     : https://prove2.me/theorems/889eac76-fcea-54b1-9142-bbdb00b30b5c
-- title:
--   Lin Deg: finrank quot succ
-- statement:
--   The Lin Deg construction uses the finrank quot succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FieldIntersectionLinearDegreeOne.lean#L78-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FieldIntersectionLinearDegreeOne.lean#L78-L88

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

theorem GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg.finrank_quot_succ (U : Submodule F (σ → F)) {e : σ → F} (h : e ∉ U) :
    Module.finrank F ((σ → F) ⧸ (U ⊔ Submodule.span F {e})) + 1 =
      Module.finrank F ((σ → F) ⧸ U) := by sorry
