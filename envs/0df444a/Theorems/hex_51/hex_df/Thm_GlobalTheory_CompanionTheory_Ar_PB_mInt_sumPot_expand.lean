-- Prove2me | Theorems.hex_51.hex_df.Thm_GlobalTheory_CompanionTheory_Ar_PB_mInt_sumPot_expand
-- name    : GlobalTheory.CompanionTheory.Ar.PB.mInt_sumPot_expand
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:06:58.290811+00:00
-- url     : https://prove2.me/theorems/51dfbb15-3414-4f4b-a340-19e82392e9d1
-- title:
--   PB: m Int sum Pot expand
-- statement:
--   The PB construction uses the m Int sum Pot expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MongeAmpereIntegralMultilinearExpansion.lean#L61-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/MongeAmpereIntegralMultilinearExpansion.lean#L61-L104

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_d7.hex_27.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_StokesA
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_f4.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralMultilinearExpansion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB

theorem GlobalTheory.CompanionTheory.Ar.PB.mInt_sumPot_expand (e : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (A : FinHolAtlas e X) (σ : Type) [Fintype σ] (U : Set X) (P : σ → LocPot X)
    (c : Fin e → σ → ℝ) (g : X → ℝ) (hN : IsNull A Uᶜ)
    (hC : ∀ a, ∀ x ∈ U, IsTwiceDifferentiableAt A (P a) x)
    (hI : ∀ w : Fin e → σ, MIntegrable A (fun i => P (w i)) g) :
    MIntegrable A (fun i => sumPot (c i) P) g ∧
      mInt A (fun i => sumPot (c i) P) g =
        ∑ w : Fin e → σ, (∏ i, c i (w i)) * mInt A (fun i => P (w i)) g := by sorry
