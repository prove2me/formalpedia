-- Prove2me | Theorems.hex_53.hex_48.Thm_P2M_GlobalTheory_FinPl_Transfer_af_ext___698707f459e1
-- name    : P2M_GlobalTheory_FinPl_Transfer_af_ext___698707f459e1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:15:50.547182+00:00
-- url     : https://prove2.me/theorems/5348e842-ca38-5f7a-8b91-311eacb0a4ca
-- title:
--   P2 M Global Theory Fin Pl Transfer af ext   698707f459e1: P2 M Global Theory Fin Pl Transfer af ext   698707f459e1
-- statement:
--   The P2 M Global Theory Fin Pl Transfer af ext   698707f459e1 construction uses the P2 M Global Theory Fin Pl Transfer af ext   698707f459e1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeisenbergCombinationEqOnVacuaOfEqOne.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HeisenbergCombinationEqOnVacuaOfEqOne.lean#L23-L24

import Mathlib
import Definitions.hex_bd.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RescOne
import Definitions.hex_a2.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRatDatum
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_c8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisOFinsetSum
import Definitions.hex_37.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HomLatticeCompletionSelfAnnihilatorAtPlaces
import Definitions.hex_f2.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemHomLatticeCompletionIffSupportedMaps
import Definitions.hex_b2.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BiCombEqLOpROp
import Definitions.hex_89.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CompletedHomLatticeStableSplitIdempotent
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_ad.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BiVacuumOperatorZeroOrLeftInvertible
import Definitions.hex_58.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsolateAbstract
import Definitions.hex_94.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergCombinationEqOnVacuaOfEqOne
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.L2.Forms MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl GlobalTheory.QTw GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.AdForm ValuativeRel
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.Transfer

theorem P2M_GlobalTheory_FinPl_Transfer_af_ext___698707f459e1 {D : D7} {x y : Af D.host.F} (h : ∀ w, evalV D.host.F w x = evalV D.host.F w y) : x = y := by sorry

alias «GlobalTheory».«FinPl».«Transfer».«af_ext''» := P2M_GlobalTheory_FinPl_Transfer_af_ext___698707f459e1
