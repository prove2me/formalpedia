-- Prove2me | Theorems.hex_49.hex_c0.Thm_P2M_GlobalTheory_LocFlatFB_mul_col_eq__67465b269a5d
-- name    : P2M_GlobalTheory_LocFlatFB_mul_col_eq__67465b269a5d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T00:08:07.971767+00:00
-- url     : https://prove2.me/theorems/49c055d9-c2e7-5b61-8f1b-f565d549df5e
-- title:
--   P2 M Global Theory Loc Flat FB mul col eq  67465b269a5d: P2 M Global Theory Loc Flat FB mul col eq  67465b269a5d
-- statement:
--   The P2 M Global Theory Loc Flat FB mul col eq  67465b269a5d construction uses the P2 M Global Theory Loc Flat FB mul col eq  67465b269a5d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FourierJacobiBesselFlatMapFactorIsLocalModel.lean#L121-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FourierJacobiBesselFlatMapFactorIsLocalModel.lean#L121-L123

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

theorem P2M_GlobalTheory_LocFlatFB_mul_col_eq__67465b269a5d {R m N Y Z : Type} [CommRing R] [Fintype N] (Q : Matrix m N R) (F : Matrix N Y R) (y : Y)
    (E : Matrix N Z R) (z : Z) (h : ∀ r, F r y = E r z) (a : m) : (Q * F) a y = (Q * E) a z := by sorry

alias «GlobalTheory».«LocFlatFB».«mul_col_eq'» := P2M_GlobalTheory_LocFlatFB_mul_col_eq__67465b269a5d
