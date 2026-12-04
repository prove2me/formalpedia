-- Prove2me | Theorems.hex_56.hex_33.Thm_P2M_GlobalTheory_FunObj_Comparison__mem_cosSet_iff_ec216230b376
-- name    : P2M_GlobalTheory_FunObj_Comparison__mem_cosSet_iff_ec216230b376
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:56:17.616617+00:00
-- url     : https://prove2.me/theorems/56333cca-75f5-5fd4-a444-615674bf1165
-- title:
--   P2 M Global Theory Fun Obj Comparison  mem cos Set iff ec216230b376: P2 M Global Theory Fun Obj Comparison  mem cos Set iff ec216230b376
-- statement:
--   The P2 M Global Theory Fun Obj Comparison  mem cos Set iff ec216230b376 construction uses the P2 M Global Theory Fun Obj Comparison  mem cos Set iff ec216230b376 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L158-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DiagonalBlockDetBlockTriangular.lean#L158-L191

import Mathlib
import Definitions.hex_a8.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsGivenStageEqOne
import Definitions.hex_c4.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesApart
import Definitions.hex_a0.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemHatMxHomLatIff
import Definitions.hex_61.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IterPrincipalSpec
import Definitions.hex_95.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockDetBlockTriangular
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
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
variable {m n : ℕ} {Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)} {Λ' : Submodule (𝓞 D.host.E) (Fin m → D.host.E)}
  {β : GL (Fin n) (EAf D)} {β' : GL (Fin m) (EAf D)}

theorem P2M_GlobalTheory_FunObj_Comparison__mem_cosSet_iff_ec216230b376 (G : GridData L sc) (hβ : IsFrame β Λ) (hβ' : IsFrame β' Λ') {e : AE D} (he : IsIdemSum e G.pl.W0)
    (κ : Cos Λ Λ' G.modul) {x : Mx D m n} (hx : IsHalf e x) :
    x ∈ cosSet e κ ↔ ∀ w ∈ G.pl.W0, ∃ y : homLat Λ Λ', Cos.mk G.modul y = κ ∧ ∀ i j,
      Valued.v (cpt (D := D) w (fr β' β (x.map (toEAf D) - y.1.map (eToEAf D)) i j)) ≤ WithZero.exp (-(cosExp G w : ℤ)) := by sorry

alias «GlobalTheory».«FunObj».«Comparison₂».«mem_cosSet_iff» := P2M_GlobalTheory_FunObj_Comparison__mem_cosSet_iff_ec216230b376
