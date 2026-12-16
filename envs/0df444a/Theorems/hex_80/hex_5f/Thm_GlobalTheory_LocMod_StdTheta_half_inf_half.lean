-- Prove2me | Theorems.hex_80.hex_5f.Thm_GlobalTheory_LocMod_StdTheta_half_inf_half
-- name    : GlobalTheory.LocMod.StdTheta.half_inf_half
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:26:53.177529+00:00
-- url     : https://prove2.me/theorems/805f7429-75a6-5d19-a078-454f317771d3
-- title:
--   Std Theta: half inf half
-- statement:
--   The Std Theta construction uses the half inf half property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PlaceModelStandardLatticeValuesAreTheta.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PlaceModelStandardLatticeValuesAreTheta.lean#L62-L65

import Mathlib
import Definitions.hex_d3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TiedAt
import Definitions.hex_d1.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TensorOneApply
import Definitions.hex_c0.hex_4b.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FourUniq
import Definitions.hex_23.hex_33.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_IpTheta
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfPartOneSubEInfSmul
import Definitions.hex_ce.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtendByZeroMemCompletedLatticeSource
import Definitions.hex_0c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardLatticeHalfEqDoubleAnnihilatorStatement
import Definitions.hex_80.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFiniteRepsHalfStandardHomModNsmulStatement
import Definitions.hex_60.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FiniteQuotientAnnihilatorStandardLatticeConjHalfStatement
import Definitions.hex_66.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlaceModelStandardLatticeValuesAreTheta
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.AdForm GlobalTheory.LocMod
noncomputable section
open GlobalTheory GlobalTheory.LocMod GlobalTheory.LocMod.StdTheta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Fin
variable {D : D7}

theorem GlobalTheory.LocMod.StdTheta.half_inf_half {e : AE D} (he : e * cA D e = 0) (S T : HSp D) {u : WO S T}
    (h1 : IsHalf e u) (h2 : IsHalf (cA D e) u) : u = 0 := by sorry
