-- Prove2me | Theorems.hex_c7.hex_c9.Thm_P2M_GlobalTheory_FlatTransLaw___mem_d50f7bd31902
-- name    : P2M_GlobalTheory_FlatTransLaw___mem_d50f7bd31902
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T21:55:51.746502+00:00
-- url     : https://prove2.me/theorems/c7c94b50-5262-5901-83fe-c9e88ea4d601
-- title:
--   P2 M Global Theory Flat Trans Law   mem d50f7bd31902: P2 M Global Theory Flat Trans Law   mem d50f7bd31902
-- statement:
--   The P2 M Global Theory Flat Trans Law   mem d50f7bd31902 construction uses the P2 M Global Theory Flat Trans Law   mem d50f7bd31902 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalFlatMapFreeEntryTranslationLawsBesselToJaco.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LocalFlatMapFreeEntryTranslationLawsBesselToJaco.lean#L31-L33

import Mathlib
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_be.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalFlatMapFreeEntryTranslationLawsBesselToJaco
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory Matrix ValuativeRel GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.LocMod
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FlatTransLaw
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_FlatTransLaw___mem_d50f7bd31902 (p : Place D k) (x : k) : p.ι x ∈ GlobalTheory.FinPl.idAt D (fun _ => True) := by sorry

alias «GlobalTheory».«FlatTransLaw».«ι_mem» := P2M_GlobalTheory_FlatTransLaw___mem_d50f7bd31902
