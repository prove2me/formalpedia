-- Prove2me | Theorems.hex_b3.hex_bf.Thm_GlobalTheory_Mem_LiftForms_inner_jV
-- name    : GlobalTheory.Mem.LiftForms.inner_jV
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:49:44.044311+00:00
-- url     : https://prove2.me/theorems/b3bf41ee-485b-5281-849d-5f72febde159
-- title:
--   Lift Forms: inner j V
-- statement:
--   The Lift Forms construction uses the inner j V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMtTieCoord.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMtTieCoord.lean#L41-L45

import Mathlib
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRangeMulVec
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_f6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMtTieCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.DivisionValues
open scoped InnerProductSpace Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftForms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
variable {R : RealDat D A Ks} {F : Face D A}

theorem GlobalTheory.Mem.LiftForms.inner_jV (hC : R.Char F) (i : Fin D.R.m) (t : T) (f g : (A.MtCSD i t).Forms) :
    inner ℂ (R.jV i t f) (R.jV i t g) = D.what₂.embLL ((A.MtCSD i t).csum f g) := by sorry
