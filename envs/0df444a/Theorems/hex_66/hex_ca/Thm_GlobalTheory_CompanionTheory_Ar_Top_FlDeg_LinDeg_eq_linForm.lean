-- Prove2me | Theorems.hex_66.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_Top_FlDeg_LinDeg_eq_linForm
-- name    : GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg.eq_linForm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T09:05:38.083316+00:00
-- url     : https://prove2.me/theorems/66ca2336-9878-586f-b01a-7cb6db26f518
-- title:
--   Lin Deg: eq lin Form
-- statement:
--   The Lin Deg construction uses the eq lin Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FieldIntersectionLinearDegreeOne.lean#L188-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/FieldIntersectionLinearDegreeOne.lean#L188-L229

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
variable {F : Type*} [Field F] {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.Top.FlDeg.LinDeg.eq_linForm (k₀ : K) (hK : ∀ a : K, a = k₀) {f : MRingOver F ι}
    (hf : IsMultiHomog f fun _ => 1) :
    f = linForm fun p => coeff (Finsupp.single p 1) f := by sorry
