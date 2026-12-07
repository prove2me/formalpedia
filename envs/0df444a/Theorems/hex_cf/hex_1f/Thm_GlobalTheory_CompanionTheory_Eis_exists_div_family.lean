-- Prove2me | Theorems.hex_cf.hex_1f.Thm_GlobalTheory_CompanionTheory_Eis_exists_div_family
-- name    : GlobalTheory.CompanionTheory.Eis.exists_div_family
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:17:50.504105+00:00
-- url     : https://prove2.me/theorems/cf1f7823-70a4-5e73-b1ef-7b5ffd4727fb
-- title:
--   Eis: exists div family
-- statement:
--   The Eis construction uses the exists div family property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZetaIntegralEisensteinResidue.lean#L84-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ZetaIntegralEisensteinResidue.lean#L84-L121

import Mathlib
import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PrinInf
import Definitions.hex_c0.hex_60.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsThetaFam
import Definitions.hex_be.hex_8f.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SkewGramHalfModule
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_26.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CoeffAtNegOneZetaOfEisCoeffAt
import Definitions.hex_8d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelEisensteinContinuationAndPoles
import Definitions.hex_a1.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ZetaIntegralEisensteinResidue
import Theorems.hex_a5.hex_ac.Thm_Formalism_L2_DIV_DivClauses_height
import Theorems.hex_a8.hex_7f.Thm_Formalism_L2_Indef_IndefCols_height

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec)
open GlobalTheory.Mem.Th (CptF)
open GlobalTheory.Core.Rk.IP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.Exh GlobalTheory.RegSW
open Filter Topology Set Metric GlobalTheory.Eis
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Eis
variable {D : D7} {V : HSp D}

theorem GlobalTheory.CompanionTheory.Eis.exists_div_family {H : ℂ → GA D (dblSp V) → ℂ} {s₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hinv : ∀ s ∈ ball s₀ r, LeftInv (GQ (dblSp V)) (H s))
    (hd : ∀ g, DifferentiableOn ℂ (H · g) (ball s₀ r))
    (hc : ContinuousOn (fun x : ℂ × GA D (dblSp V) => H x.1 x.2) (ball s₀ r ×ˢ univ))
    (hB : ∃ (C : ℝ) (N : ℕ), ∀ s ∈ ball s₀ r, ∀ g, ‖H s g‖ ≤ C * GlobalTheory.Grow.height (dblSp V) g ^ N) :
    ∃ H' : ℂ → GA D (dblSp V) → ℂ,
      (∀ s ∈ ball s₀ (r / 2), LeftInv (GQ (dblSp V)) (H' s)) ∧
      (∀ g, DifferentiableOn ℂ (H' · g) (ball s₀ (r / 2))) ∧
      ContinuousOn (fun x : ℂ × GA D (dblSp V) => H' x.1 x.2) (ball s₀ (r / 2) ×ˢ univ) ∧
      (∃ (C : ℝ) (N : ℕ), ∀ s ∈ ball s₀ (r / 2), ∀ g, ‖H' s g‖ ≤ C * GlobalTheory.Grow.height (dblSp V) g ^ N) ∧
      ∀ s g, H s g = H s₀ g + (s - s₀) * H' s g := by sorry
