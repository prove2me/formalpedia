-- Prove2me | Theorems.hex_6a.hex_a3.Thm_P2M_GlobalTheory_LocMod_TransLaw_map___mul_rat_98b3120a3a3b
-- name    : P2M_GlobalTheory_LocMod_TransLaw_map___mul_rat_98b3120a3a3b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T21:54:36.622472+00:00
-- url     : https://prove2.me/theorems/6aa3a26a-b027-5f5e-99bc-325cbe68b7a9
-- title:
--   P2 M Global Theory Loc Mod Trans Law map   mul rat 98b3120a3a3b: P2 M Global Theory Loc Mod Trans Law map   mul rat 98b3120a3a3b
-- statement:
--   The P2 M Global Theory Loc Mod Trans Law map   mul rat 98b3120a3a3b construction uses the P2 M Global Theory Loc Mod Trans Law map   mul rat 98b3120a3a3b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalFlatMapTranslationLawsJacobiToBesselFree.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalFlatMapTranslationLawsJacobiToBesselFree.lean#L51-L54

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_a7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CmHostImaginaryGeneratorNeZero
import Definitions.hex_75.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalFlatMapTranslationLawsJacobiToBesselFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.LocMod
open GlobalTheory GlobalTheory.LocMod GlobalTheory.LocMod.TransLaw
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem P2M_GlobalTheory_LocMod_TransLaw_map___mul_rat_98b3120a3a3b {a b c : Type} [Fintype b] (M : Matrix a b k) (N : Matrix b c D.host.E) :
    M.map p.ι * N.map (incA D) = (M * N.map p.pr).map p.ι := by sorry

alias «GlobalTheory».«LocMod».«TransLaw».«map_ι_mul_rat» := P2M_GlobalTheory_LocMod_TransLaw_map___mul_rat_98b3120a3a3b
