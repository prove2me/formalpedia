-- Prove2me | Theorems.hex_7a.hex_87.Thm_P2M_GlobalTheory_FlatTrans_mul_map___mul_7b173012c0f6
-- name    : P2M_GlobalTheory_FlatTrans_mul_map___mul_7b173012c0f6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T00:39:56.944847+00:00
-- url     : https://prove2.me/theorems/7a87f2f2-26e3-50cb-81dc-11a3849dfef3
-- title:
--   P2 M Global Theory Flat Trans mul map   mul 7b173012c0f6: P2 M Global Theory Flat Trans mul map   mul 7b173012c0f6
-- statement:
--   The P2 M Global Theory Flat Trans mul map   mul 7b173012c0f6 construction uses the P2 M Global Theory Flat Trans mul map   mul 7b173012c0f6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalFlatMapFactorIntertwinesTranslations.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalFlatMapFactorIntertwinesTranslations.lean#L21-L24

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_06.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilCharacterSplitPlaceExistsContinuousNontriviaStatement
import Definitions.hex_53.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapsPreserveSchwartzBruhatAndSurjectiveStatement
import Definitions.hex_1b.hex_38.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SingleMemIdAt
import Definitions.hex_3b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalFlatMapFactorIntertwinesTranslations
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FlatTrans
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (p : Place D k)

theorem P2M_GlobalTheory_FlatTrans_mul_map___mul_7b173012c0f6 {a b l m : Type} [Fintype a] [Fintype b] (A : Matrix m a (AE D)) (M : Matrix a b k)
    (C : Matrix b l (AE D)) : A * M.map p.ι * C = (A.map p.π * M * C.map p.π).map p.ι := by sorry

alias «GlobalTheory».«FlatTrans».«mul_map_ι_mul» := P2M_GlobalTheory_FlatTrans_mul_map___mul_7b173012c0f6
