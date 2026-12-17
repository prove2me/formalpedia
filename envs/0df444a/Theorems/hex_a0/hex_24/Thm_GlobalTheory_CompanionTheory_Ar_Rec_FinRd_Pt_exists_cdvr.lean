-- Prove2me | Theorems.hex_a0.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_Rec_FinRd_Pt_exists_cdvr
-- name    : GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Pt.exists_cdvr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:42:56.05506+00:00
-- url     : https://prove2.me/theorems/a0244cf7-05a8-561c-8888-bbc148f792c8
-- title:
--   Pt: exists cdvr
-- statement:
--   The Pt construction uses the exists cdvr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootOriginGenericFrameBound.lean#L93-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootOriginGenericFrameBound.lean#L93-L129

import Mathlib
import Definitions.hex_57.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelSigBijective
import Definitions.hex_71.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PartnerPointIntegralModel
import Definitions.hex_28.hex_35.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FirstFormIffSecondForm
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_57.hex_c8.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NaturalOfChartIndep
import Definitions.hex_b4.hex_1b.Def_Development_WeilBound_CoreStatements_AdicCompleteSpans_MinorC
import Definitions.hex_49.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginGenericFrameBound
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_82.hex_b6.Thm_GlobalTheory_ClosedPol_exists_cdvr
import Theorems.hex_25.hex_9f.Thm_GlobalTheory_PrimeUnif_exists_cdvr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Rec.FinRd GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Pt
open scoped NormedField Valued
variable {p : ℕ} [hp : Fact p.Prime]
variable (L : IntermediateField ℚ_[p] (PadicAlgCl p))
attribute [local instance] unitBall

theorem GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Pt.exists_cdvr [FiniteDimensional ℚ_[p] L] :
    ∃ (T : CDVR) (j : T.Fr →+* PadicAlgCl p), T.FinRes ∧ ((p : ℕ) : T.V) ∈ IsLocalRing.maximalIdeal T.V ∧
      (∀ x ∈ L, x ∈ Set.range j) ∧
      ∀ x : T.Fr, x ≠ 0 → ‖j x‖ = (p : ℝ) ^ (-((vV T.V x : ℝ) / (vV T.V ((p : ℕ) : T.Fr) : ℝ))) := by sorry
