-- Prove2me | Theorems.hex_70.hex_94.Thm_P2M_GlobalTheory_LocMod_TransLaw___mul_incA_0ffd02c2c0a2
-- name    : P2M_GlobalTheory_LocMod_TransLaw___mul_incA_0ffd02c2c0a2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T21:56:00.787261+00:00
-- url     : https://prove2.me/theorems/70940e10-e61d-50fc-84cc-605e8e398585
-- title:
--   P2 M Global Theory Loc Mod Trans Law   mul inc A 0ffd02c2c0a2: P2 M Global Theory Loc Mod Trans Law   mul inc A 0ffd02c2c0a2
-- statement:
--   The P2 M Global Theory Loc Mod Trans Law   mul inc A 0ffd02c2c0a2 construction uses the P2 M Global Theory Loc Mod Trans Law   mul inc A 0ffd02c2c0a2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalFlatMapTranslationLawsJacobiToBesselFree.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalFlatMapTranslationLawsJacobiToBesselFree.lean#L43-L46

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

theorem P2M_GlobalTheory_LocMod_TransLaw___mul_incA_0ffd02c2c0a2 (x : k) (b : D.host.E) : p.ι x * incA D b = p.ι (x * p.pr b) := by sorry

alias «GlobalTheory».«LocMod».«TransLaw».«ι_mul_incA» := P2M_GlobalTheory_LocMod_TransLaw___mul_incA_0ffd02c2c0a2
