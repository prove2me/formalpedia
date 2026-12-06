-- Prove2me | Theorems.hex_4d.hex_ea.Thm_P2M_GlobalTheory_FunObj_Comparison__mem_cosSet_iff_cosetSet_221b1b3d9f79
-- name    : P2M_GlobalTheory_FunObj_Comparison__mem_cosSet_iff_cosetSet_221b1b3d9f79
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:32:03.388614+00:00
-- url     : https://prove2.me/theorems/4deaa5e2-eea8-522b-8393-78ee2c9b4369
-- title:
--   P2 M Global Theory Fun Obj Comparison  mem cos Set iff coset Set 221b1b3d9f79: P2 M Global Theory Fun Obj Comparison  mem cos Set iff coset Set 221b1b3d9f79
-- statement:
--   The P2 M Global Theory Fun Obj Comparison  mem cos Set iff coset Set 221b1b3d9f79 construction uses the P2 M Global Theory Fun Obj Comparison  mem cos Set iff coset Set 221b1b3d9f79 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L215-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L215-L220

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Definitions.hex_61.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterPrincipalSpec
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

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
variable {G : GridData L sc} (B : Frames G) (t : T) (w : Pl D.host.E)

theorem P2M_GlobalTheory_FunObj_Comparison__mem_cosSet_iff_cosetSet_221b1b3d9f79 {μ₀ : T} (hL : L.Is μ₀) {e : AE D} (he : IsIdemSum e G.pl.W0) {i : ℕ} (hi : i < D.R.m)
    (κ : G.CosAt i) {x : Mx D (G.V (.grid i 0)).rank (G.V (.grid (i + 1) 0)).rank} (hx : IsHalf e x) :
    x ∈ cosSet e κ ↔ ∀ w ∈ G.pl.W0, B.coord t w (X := (i, 0)) (Y := (i + 1, 0)) ⟨hi.le, Nat.zero_le _⟩ ⟨hi, Nat.zero_le _⟩
      (x.map (cpt (D := D) w ∘ toEAf D)) ∈ cosetSet t w B hi κ := by sorry

alias «GlobalTheory».«FunObj».«Comparison₂».«mem_cosSet_iff_cosetSet» := P2M_GlobalTheory_FunObj_Comparison__mem_cosSet_iff_cosetSet_221b1b3d9f79
