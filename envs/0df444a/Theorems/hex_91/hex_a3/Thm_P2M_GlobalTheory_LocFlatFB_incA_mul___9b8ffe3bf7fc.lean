-- Prove2me | Theorems.hex_91.hex_a3.Thm_P2M_GlobalTheory_LocFlatFB_incA_mul___9b8ffe3bf7fc
-- name    : P2M_GlobalTheory_LocFlatFB_incA_mul___9b8ffe3bf7fc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T00:08:21.38484+00:00
-- url     : https://prove2.me/theorems/91a39a81-9815-56c6-8efb-846071268782
-- title:
--   P2 M Global Theory Loc Flat FB inc A mul   9b8ffe3bf7fc: P2 M Global Theory Loc Flat FB inc A mul   9b8ffe3bf7fc
-- statement:
--   The P2 M Global Theory Loc Flat FB inc A mul   9b8ffe3bf7fc construction uses the P2 M Global Theory Loc Flat FB inc A mul   9b8ffe3bf7fc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FourierJacobiBesselFlatMapFactorIsLocalModel.lean#L221-L223
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FourierJacobiBesselFlatMapFactorIsLocalModel.lean#L221-L223

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_53.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapsPreserveSchwartzBruhatAndSurjectiveStatement
import Definitions.hex_c3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergFrameHalfInverseStatement
import Definitions.hex_f4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilCharacterSplitPlaceExistsContinuousNontrivia
import Definitions.hex_8f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousCharactersLocallyConstantNonarchLocalF
import Definitions.hex_75.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FourierJacobiBesselFlatMapFactorIsLocalModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod GlobalTheory.StepData
noncomputable section
open GlobalTheory GlobalTheory.LocFlatFB
open GlobalTheory.LocFlat
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  (p : Place D k)

theorem P2M_GlobalTheory_LocFlatFB_incA_mul___9b8ffe3bf7fc (a : D.host.E) (x : k) : (incA D a : AE D) * p.ι x = p.ι (p.pr a * x) := by sorry

alias «GlobalTheory».«LocFlatFB».«incA_mul_ι» := P2M_GlobalTheory_LocFlatFB_incA_mul___9b8ffe3bf7fc
