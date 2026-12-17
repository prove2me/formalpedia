-- Prove2me | Theorems.hex_d9.hex_f8.Thm_P2M_GlobalTheory_LocMod_StdTheta_half_div__e1bb8a53984d
-- name    : P2M_GlobalTheory_LocMod_StdTheta_half_div__e1bb8a53984d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:23:21.495568+00:00
-- url     : https://prove2.me/theorems/d9f8bb50-26dd-59e4-907c-cb7df0f75343
-- title:
--   P2 M Global Theory Loc Mod Std Theta half div  e1bb8a53984d: P2 M Global Theory Loc Mod Std Theta half div  e1bb8a53984d
-- statement:
--   The P2 M Global Theory Loc Mod Std Theta half div  e1bb8a53984d construction uses the P2 M Global Theory Loc Mod Std Theta half div  e1bb8a53984d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PlaceModelStandardLatticeValuesAreTheta.lean#L67-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/PlaceModelStandardLatticeValuesAreTheta.lean#L67-L77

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
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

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

theorem P2M_GlobalTheory_LocMod_StdTheta_half_div__e1bb8a53984d (S T : HSp D) {e : AE D} {k : ℕ} (hk : 0 < k) {s : WO S T} (hs : IsHalf e s) :
    ∃ t, IsHalf e t ∧ k • t = s := by sorry

alias «GlobalTheory».«LocMod».«StdTheta».«half_div'» := P2M_GlobalTheory_LocMod_StdTheta_half_div__e1bb8a53984d
