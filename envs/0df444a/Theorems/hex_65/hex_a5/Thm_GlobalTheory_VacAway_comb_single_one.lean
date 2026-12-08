-- Prove2me | Theorems.hex_65.hex_a5.Thm_GlobalTheory_VacAway_comb_single_one
-- name    : GlobalTheory.VacAway.comb_single_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T02:59:18.774857+00:00
-- url     : https://prove2.me/theorems/65a5d8e6-be1a-56ce-9fee-bb943026ebb3
-- title:
--   Vac Away: comb single one
-- statement:
--   The Vac Away construction uses the comb single one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeisenbergCombAwayFromPlaceKeepsVacuum.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeisenbergCombAwayFromPlaceKeepsVacuum.lean#L30-L33

import Mathlib
import Definitions.hex_f5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ValQOfValQr
import Definitions.hex_c8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisOFinsetSum
import Definitions.hex_1d.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalSchrodingerModelUniqTransportExists
import Definitions.hex_ac.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombAwayFromPlaceKeepsVacuum
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app
import Theorems.hex_a0.hex_81.Thm_Formalism_NormUnitaryCountingLemmas_NMul_comb
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl ValuativeRel
open GlobalTheory.PosOne (toOne Covers TriPos)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ RFJ)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.QVal GlobalTheory.FinPl
noncomputable section
open GlobalTheory GlobalTheory.VacAway
variable {D : D7}

theorem GlobalTheory.VacAway.comb_single_one (ψ : AddChar (AF D.host.F) ℂ) (S T : HSp D) (y : WO S T) (f : WO S T → ℂ) :
    comb ψ S T (Finsupp.single y 1) f = heisO ψ S T y f := by sorry
