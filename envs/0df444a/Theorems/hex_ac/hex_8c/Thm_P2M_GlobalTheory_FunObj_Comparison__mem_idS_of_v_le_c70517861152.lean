-- Prove2me | Theorems.hex_ac.hex_8c.Thm_P2M_GlobalTheory_FunObj_Comparison__mem_idS_of_v_le_c70517861152
-- name    : P2M_GlobalTheory_FunObj_Comparison__mem_idS_of_v_le_c70517861152
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:31:15.176825+00:00
-- url     : https://prove2.me/theorems/ac8c70be-3d2b-5b93-8dca-96b008f1d9dd
-- title:
--   P2 M Global Theory Fun Obj Comparison  mem id S of v le c70517861152: P2 M Global Theory Fun Obj Comparison  mem id S of v le c70517861152
-- statement:
--   The P2 M Global Theory Fun Obj Comparison  mem id S of v le c70517861152 construction uses the P2 M Global Theory Fun Obj Comparison  mem id S of v le c70517861152 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L55-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L55-L63

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Definitions.hex_61.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterPrincipalSpec
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_0a.hex_02.Thm_GlobalTheory_SepPoints_MeetsFibres_inf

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

theorem P2M_GlobalTheory_FunObj_Comparison__mem_idS_of_v_le_c70517861152 {ι : Type} {S : Finset ι} {w : ι → Pl D.host.E} {e : ι → ℕ} {𝔪 : Ideal (𝓞 D.host.E)} (h0 : 𝔪 ≠ ⊥)
    (h : 𝔪 = S.inf fun i => (w i).asIdeal ^ e i) {s : OA D}
    (hs : ∀ i ∈ S, Valued.v (cpt (D := D) (w i) s.1) ≤ WithZero.exp (-(e i : ℤ))) : s ∈ idS D.host.F 𝔪 := by sorry

alias «GlobalTheory».«FunObj».«Comparison₂».«mem_idS_of_v_le» := P2M_GlobalTheory_FunObj_Comparison__mem_idS_of_v_le_c70517861152
