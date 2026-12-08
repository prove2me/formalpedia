-- Prove2me | Theorems.hex_c6.hex_67.Thm_P2M_GlobalTheory_LocMod_TransLaw_mxAt_of___2cb87b4aa89c
-- name    : P2M_GlobalTheory_LocMod_TransLaw_mxAt_of___2cb87b4aa89c
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T21:53:43.597336+00:00
-- url     : https://prove2.me/theorems/c667d4b0-e949-508e-88a6-355d66aceb1c
-- title:
--   P2 M Global Theory Loc Mod Trans Law mx At of   2cb87b4aa89c: P2 M Global Theory Loc Mod Trans Law mx At of   2cb87b4aa89c
-- statement:
--   The P2 M Global Theory Loc Mod Trans Law mx At of   2cb87b4aa89c construction uses the P2 M Global Theory Loc Mod Trans Law mx At of   2cb87b4aa89c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalFlatMapTranslationLawsJacobiToBesselFree.lean#L78-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalFlatMapTranslationLawsJacobiToBesselFree.lean#L78-L84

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

theorem P2M_GlobalTheory_LocMod_TransLaw_mxAt_of___2cb87b4aa89c {m' n' : ℕ} (M : Mx D m' n') (hM : ∀ i j, ∃ x, M i j = p.ι x) :
    GlobalTheory.FinPl.MxAt (fun _ => True) M := by sorry

alias «GlobalTheory».«LocMod».«TransLaw».«mxAt_of_ι» := P2M_GlobalTheory_LocMod_TransLaw_mxAt_of___2cb87b4aa89c
