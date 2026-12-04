-- Prove2me | Theorems.hex_c3.hex_9b.Thm_GlobalTheory_Mem_R3_GoodProj_rowForm_rE
-- name    : GlobalTheory.Mem.R3.GoodProj.rowForm_rE
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:49:17.187185+00:00
-- url     : https://prove2.me/theorems/c39bfa88-41f7-516e-ab6d-7f2f9fd70e55
-- title:
--   Good Proj: row Form r E
-- statement:
--   The Good Proj construction uses the row Form r E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MapOpOfKForm.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MapOpOfKForm.lean#L13-L27

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_b8.hex_67.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PlaceCharacterEqReferenceIff
import Definitions.hex_6a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MapOpOfKForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.GoodProj

theorem GlobalTheory.Mem.R3.GoodProj.rowForm_rE {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} {s : ℕ}
    (ok : A.fam.Ok s) (P : Subgroup G) (ψ : P →* D.what₂.LLˣ) (t : T) (x : Fin (rDim D A P ψ t) → D.what₂.LL) :
    rowForm A P ψ t ((rE D A P ψ t).mulVec x) =
      (A.MtildeCSD t).gaOp (A.leftGroupActionRight t) (idemOf A.X) (rowForm A P ψ t x) := by sorry
