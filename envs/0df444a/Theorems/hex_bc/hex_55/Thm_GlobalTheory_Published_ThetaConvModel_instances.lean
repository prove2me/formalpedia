-- Prove2me | Theorems.hex_bc.hex_55.Thm_GlobalTheory_Published_ThetaConvModel_instances
-- name    : GlobalTheory.Published.ThetaConvModel.instances
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:31:43.451747+00:00
-- url     : https://prove2.me/theorems/bc55bacf-7fa4-5a47-b4b7-e6a8c1bcb765
-- title:
--   Theta Conv Model: instances
-- statement:
--   The Theta Conv Model construction uses the instances property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsSchwartz.lean#L95-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsSchwartz.lean#L95-L105

import Mathlib
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_c3.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_FirstClauseRankZero
import Definitions.hex_c3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemSchwartzAOfIsSchwartzBruhat
import Definitions.hex_49.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsArchEquivEq
import Definitions.hex_fe.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsSchwartz_4574905ec869e469
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos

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
open GlobalTheory.SiegelFormula GlobalTheory.SiegelFormula.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.ThetaConvModel
variable {D : D7}

theorem GlobalTheory.Published.ThetaConvModel.instances (H : GlobalTheory.Published.WeilThetaConvergence) (D : D7) (n : ℕ) (hn : 1 ≤ n) :
    (∃ (θ : InfFam D) (Φ : schwartzA θ (pos D 1).rank n), IsInfFam θ ∧
      0 < absThetaInt (pos D 1) Measure.haar Φ.1 ∧ absThetaInt (pos D 1) Measure.haar Φ.1 < ⊤) ∧
    (∃ (θ : InfFam D) (Φ : schwartzA θ (dblSp (pos D 2)).rank 1), IsInfFam θ ∧ Formalism.MainNotions.SchurIrreducible.wittIdx (dblSp (pos D 2)) = 2 ∧
      0 < absThetaInt (dblSp (pos D 2)) Measure.haar Φ.1 ∧ absThetaInt (dblSp (pos D 2)) Measure.haar Φ.1 < ⊤) := by sorry
