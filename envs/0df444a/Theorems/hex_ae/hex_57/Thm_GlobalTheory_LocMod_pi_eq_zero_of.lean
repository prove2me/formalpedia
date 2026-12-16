-- Prove2me | Theorems.hex_ae.hex_57.Thm_GlobalTheory_LocMod_pi_eq_zero_of
-- name    : GlobalTheory.LocMod.pi_eq_zero_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:34:13.21648+00:00
-- url     : https://prove2.me/theorems/ae577ef2-7342-5cdc-b9e1-f45561930c7a
-- title:
--   Loc Mod: pi eq zero of
-- statement:
--   The Loc Mod construction uses the pi eq zero of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RationalDatumThetaFactorsPlaceByPlace.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/RationalDatumThetaFactorsPlaceByPlace.lean#L23-L26

import Mathlib
import Definitions.hex_d3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TiedAt
import Definitions.hex_d1.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TensorOneApply
import Definitions.hex_bd.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceIdempotentMulIdemSumEqZeroOfNotMemStatement
import Definitions.hex_9f.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardLatticeHomCompletionStableSplitIdempotenStatement
import Definitions.hex_cf.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatHalfEqOfEqOnRationalStatement
import Definitions.hex_ca.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlaceModelStandardLatticeValuesAreThetaStatement
import Definitions.hex_fe.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSchwartzBruhatTensorHalfAddPlaceIdempotentStatement
import Definitions.hex_88.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsLocalModelTensorWithHalfFunctionStatement
import Definitions.hex_fb.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPlaceModelTensorIntegralIndicatorStatement
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceIntegralMatrixIndicatorMemSchwartzBruhStatement
import Definitions.hex_0e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RationalDatumThetaFactorsPlaceByPlace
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.SeeSaw GlobalTheory.AdForm GlobalTheory.LocMod
open GlobalTheory GlobalTheory.LocMod

theorem GlobalTheory.LocMod.pi_eq_zero_of {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (p : Place D k) {e : AE D} (h : e * p.e = 0) : p.π e = 0 := by sorry
