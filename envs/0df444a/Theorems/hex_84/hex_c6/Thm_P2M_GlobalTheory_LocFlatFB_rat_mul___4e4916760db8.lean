-- Prove2me | Theorems.hex_84.hex_c6.Thm_P2M_GlobalTheory_LocFlatFB_rat_mul___4e4916760db8
-- name    : P2M_GlobalTheory_LocFlatFB_rat_mul___4e4916760db8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T00:07:16.252472+00:00
-- url     : https://prove2.me/theorems/84c67d1b-0b36-531b-b407-28beff1ca8aa
-- title:
--   P2 M Global Theory Loc Flat FB rat mul   4e4916760db8: P2 M Global Theory Loc Flat FB rat mul   4e4916760db8
-- statement:
--   The P2 M Global Theory Loc Flat FB rat mul   4e4916760db8 construction uses the P2 M Global Theory Loc Flat FB rat mul   4e4916760db8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FourierJacobiBesselFlatMapFactorIsLocalModel.lean#L225-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/FourierJacobiBesselFlatMapFactorIsLocalModel.lean#L225-L229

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

theorem P2M_GlobalTheory_LocFlatFB_rat_mul___4e4916760db8 {l m n : ℕ} (M : Matrix (Fin l) (Fin m) D.host.E) (N : Matrix (Fin m) (Fin n) k) :
    (rat M : Mx D l m) * (N.map p.ι : Mx D m n) = (M.map p.pr * N).map p.ι := by sorry

alias «GlobalTheory».«LocFlatFB».«rat_mul_ι» := P2M_GlobalTheory_LocFlatFB_rat_mul___4e4916760db8
