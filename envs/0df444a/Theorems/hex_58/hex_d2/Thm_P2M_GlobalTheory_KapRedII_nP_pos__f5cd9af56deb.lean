-- Prove2me | Theorems.hex_58.hex_d2.Thm_P2M_GlobalTheory_KapRedII_nP_pos__f5cd9af56deb
-- name    : P2M_GlobalTheory_KapRedII_nP_pos__f5cd9af56deb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:46:41.957797+00:00
-- url     : https://prove2.me/theorems/58d29c30-72e8-5086-b114-f8efc229054e
-- title:
--   P2 M Global Theory Kap Red II n P pos  f5cd9af56deb: P2 M Global Theory Kap Red II n P pos  f5cd9af56deb
-- statement:
--   The P2 M Global Theory Kap Red II n P pos  f5cd9af56deb construction uses the P2 M Global Theory Kap Red II n P pos  f5cd9af56deb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsVecOfNe.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsVecOfNe.lean#L45-L48

import Mathlib
import Definitions.hex_dc.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GoodProjectorSmallestSpaceForms
import Definitions.hex_fd.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsVecOfNe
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
open GlobalTheory GlobalTheory.KapRedII
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem P2M_GlobalTheory_KapRedII_nP_pos__f5cd9af56deb (F : Face D A) (b : Bool) : 0 < RealDat.nP F b := by sorry

alias «GlobalTheory».«KapRedII».«nP_pos'» := P2M_GlobalTheory_KapRedII_nP_pos__f5cd9af56deb
