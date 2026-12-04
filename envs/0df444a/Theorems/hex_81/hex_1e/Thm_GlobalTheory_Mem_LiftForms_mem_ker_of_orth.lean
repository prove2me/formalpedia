-- Prove2me | Theorems.hex_81.hex_1e.Thm_GlobalTheory_Mem_LiftForms_mem_ker_of_orth
-- name    : GlobalTheory.Mem.LiftForms.mem_ker_of_orth
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T03:50:48.09273+00:00
-- url     : https://prove2.me/theorems/811ebd7d-fa62-57c5-bba7-8d254e1debe4
-- title:
--   Lift Forms: mem ker of orth
-- statement:
--   The Lift Forms construction uses the mem ker of orth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMtTieCoord.lean#L63-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsMtTieCoord.lean#L63-L79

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

theorem GlobalTheory.Mem.LiftForms.mem_ker_of_orth (hZ : R.LRatZ F) (i : Fin D.R.m) (t : T) (w : (R.HV i t).H)
    (hw : ∀ f ∈ (R.toCx F).zs.Zl i t, inner ℂ (R.jV i t f) w = 0) : w ∈ LinearMap.ker (R.thG i t) := by sorry
