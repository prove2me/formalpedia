-- Prove2me | Theorems.hex_72.hex_ff.Thm_GlobalTheory_SiegelSchwartz_Model_hyps_hold
-- name    : GlobalTheory.SiegelSchwartz.Model.hyps_hold
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T05:41:51.54489+00:00
-- url     : https://prove2.me/theorems/72ffc44f-28ad-5ad6-a5e7-0a43bf78cf00
-- title:
--   Model: hyps hold
-- statement:
--   The Model construction uses the hyps hold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/LeftInvTerm.lean#L23-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/LeftInvTerm.lean#L23-L44

import Mathlib
import Definitions.hex_4a.hex_1b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilSiegelFormula_8ab34a23f7f69cc1
import Definitions.hex_c3.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_FirstClauseRankZero
import Definitions.hex_3d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HypsSatisfiable
import Definitions.hex_3c.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ShiftedAdditiveCharacterArchimedeanParameters
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_0c.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LeftInvTerm_8490c51f15d16bc2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SiegelSchwartz GlobalTheory.SiegelSchwartz.Model
open GlobalTheory.StdUnn
variable {D : D7} {n : ℕ}

theorem GlobalTheory.SiegelSchwartz.Model.hyps_hold (D : D7) (n : ℕ) (V : HSp D) :
    ∃ (ψ : AddChar (AF D.host.F) ℂ) (χ : (AE D)ˣ →* Circle) (θ : InfFam D) (μ : Measure (Mx D V.rank n))
      (𝓕 : Set (Mx D V.rank n)) (ω : G D n →* Module.End ℂ (schwartzA θ V.rank n)) (ν : Measure (GA D V))
      (Φ : schwartzA θ V.rank n), IsCharAF D.host.F ψ ∧ IsHeckeChar D χ ∧ ResEta D χ V.rank ∧ IsInfFam θ ∧
        IsCovolOne (ratMx D V.rank n) μ 𝓕 ∧ IsWeilSch ψ χ θ V μ ω ∧ ν.IsHaarMeasure ∧ Φ.1 0 ≠ 0 := by sorry
