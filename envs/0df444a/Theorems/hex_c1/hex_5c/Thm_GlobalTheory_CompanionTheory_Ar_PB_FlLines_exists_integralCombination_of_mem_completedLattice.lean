-- Prove2me | Theorems.hex_c1.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_PB_FlLines_exists_integralCombination_of_mem_completedLattice
-- name    : GlobalTheory.CompanionTheory.Ar.PB.FlLines.exists_integralCombination_of_mem_completedLattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:45:23.67622+00:00
-- url     : https://prove2.me/theorems/c15cc9ce-7e5b-539b-941c-be76ce19dba6
-- title:
--   Fl Lines: exists integral Combination of mem completed Lattice
-- statement:
--   The Fl Lines construction uses the exists integral Combination of mem completed Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagHeightPolynomialWeightForm.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagHeightPolynomialWeightForm.lean#L22-L31

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_64.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FormPolyIsHomogeneousAndEval
import Definitions.hex_e9.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_KillNoneFormPoly
import Definitions.hex_4e.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHFlProdLinear
import Definitions.hex_42.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagHeightPolynomialWeightForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open GlobalTheory.CompanionTheory.Ar.PB.FlLines
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]

theorem GlobalTheory.CompanionTheory.Ar.PB.FlLines.exists_integralCombination_of_mem_completedLattice {A B D : Type} [Fintype A] [Fintype B] [Fintype D] (ca : A → ℤ) (bb : A → D → ℤ) (P : B → ℤ)
    (G : D → B → ℤ) :
    ∑ k, (∑ a, ca a * bb a k) * ∑ w, P w * G k w = ∑ a, ∑ w, (P w * ca a) * ∑ k, bb a k * G k w := by sorry
