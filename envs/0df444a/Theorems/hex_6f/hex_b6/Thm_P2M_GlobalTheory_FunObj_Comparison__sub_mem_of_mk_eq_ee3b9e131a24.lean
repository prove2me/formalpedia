-- Prove2me | Theorems.hex_6f.hex_b6.Thm_P2M_GlobalTheory_FunObj_Comparison__sub_mem_of_mk_eq_ee3b9e131a24
-- name    : P2M_GlobalTheory_FunObj_Comparison__sub_mem_of_mk_eq_ee3b9e131a24
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:31:21.484646+00:00
-- url     : https://prove2.me/theorems/6fb69871-c77e-508d-9075-a6c6527f22e1
-- title:
--   P2 M Global Theory Fun Obj Comparison  sub mem of mk eq ee3b9e131a24: P2 M Global Theory Fun Obj Comparison  sub mem of mk eq ee3b9e131a24
-- statement:
--   The P2 M Global Theory Fun Obj Comparison  sub mem of mk eq ee3b9e131a24 construction uses the P2 M Global Theory Fun Obj Comparison  sub mem of mk eq ee3b9e131a24 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L143-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L143-L145

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Definitions.hex_61.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterPrincipalSpec
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.FunObj GlobalTheory.FunObj.Comparison₂
open GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.StdFrames Formalism.L2.Host Formalism.L2.DIV ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField GlobalTheory.FunObj.borelKw GlobalTheory.FunObj.borelSpaceKw
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts}
variable {m n : ℕ} {Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)} {Λ' : Submodule (𝓞 D.host.E) (Fin m → D.host.E)}
  {β : GL (Fin n) (EAf D)} {β' : GL (Fin m) (EAf D)}

theorem P2M_GlobalTheory_FunObj_Comparison__sub_mem_of_mk_eq_ee3b9e131a24 {𝔪 : Ideal (𝓞 D.host.E)} {y y' : homLat Λ Λ'} (h : Cos.mk 𝔪 y' = Cos.mk 𝔪 y) :
    y'.1 - y.1 ∈ 𝔪 • homLat Λ Λ' := by sorry

alias «GlobalTheory».«FunObj».«Comparison₂».«sub_mem_of_mk_eq» := P2M_GlobalTheory_FunObj_Comparison__sub_mem_of_mk_eq_ee3b9e131a24
