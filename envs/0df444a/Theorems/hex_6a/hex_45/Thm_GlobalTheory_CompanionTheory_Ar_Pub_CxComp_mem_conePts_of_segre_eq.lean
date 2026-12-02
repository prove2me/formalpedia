-- Prove2me | Theorems.hex_6a.hex_45.Thm_GlobalTheory_CompanionTheory_Ar_Pub_CxComp_mem_conePts_of_segre_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Pub.CxComp.mem_conePts_of_segre_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:09:18.77889+00:00
-- url     : https://prove2.me/theorems/6a45b2f2-4877-50e6-8a73-34df8d663137
-- title:
--   Cx Comp: mem cone Pts of segre eq
-- statement:
--   The Cx Comp construction uses the mem cone Pts of segre eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ConePtsSubsetMcPtsOfMinimal.lean#L37-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/ConePtsSubsetMcPtsOfMinimal.lean#L37-L47

import Mathlib
import Definitions.hex_17.hex_d9.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Metrics__PoincareLelong_e61d89ea90cf58ae
import Definitions.hex_cd.hex_cd.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Metrics__SheetDensityEqSetSheetDensity_cb85824e9bfdd8ba
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_71.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGood
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_d5.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CxPosDens
import Definitions.hex_a5.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CxSimple
import Definitions.hex_d0.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PComponentsMeetNull
import Definitions.hex_86.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartDimLt
import Definitions.hex_84.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartRatioImageNull
import Definitions.hex_87.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PComponentResFibreSum
import Definitions.hex_c1.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConePtsSubsetMcPtsOfMinimal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Pub.CxInt GlobalTheory.CompanionTheory.Ar.Pub.CxComp Filter Topology
open ReciprocityTheory.AnForm.R (conePts)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Pub GlobalTheory.CompanionTheory.Ar.Pub.CxComp
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {e : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Pub.CxComp.mem_conePts_of_segre_eq {P : Ideal (MRing ι)} {Q : Ideal (MRingOver ℂ ι)} (hP : IsArithVar P (e + 1))
    (hQ : Q ∈ (cxIdeal P).minimalPrimes) {z z' : (Σ k, ι k) → ℂ} (hz : z ∈ conePts Q)
    (hz' : ∀ k, ∃ i, z' ⟨k, i⟩ ≠ 0) (hs : segre z = segre z') : z' ∈ conePts Q := by sorry
