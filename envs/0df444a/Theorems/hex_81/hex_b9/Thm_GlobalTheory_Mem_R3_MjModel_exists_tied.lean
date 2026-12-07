-- Prove2me | Theorems.hex_81.hex_b9.Thm_GlobalTheory_Mem_R3_MjModel_exists_tied
-- name    : GlobalTheory.Mem.R3.MjModel.exists_tied
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:23:14.044022+00:00
-- url     : https://prove2.me/theorems/81b9b0bc-6998-5028-9465-955c3a5fe718
-- title:
--   Mj Model: exists tied
-- statement:
--   The Mj Model construction uses the exists tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EmbeddingOneApplyDivThree.lean#L97-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EmbeddingOneApplyDivThree.lean#L97-L99

import Mathlib
import Definitions.hex_14.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MapSeqIndAll
import Definitions.hex_6c.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingOneApplyDivThree
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField Formalism.L2.DIV Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.MjModel
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.RecTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat3 D A3 Ks} {F : Face3 D A3}
  {X0 : BaseLevelRowSide D} {Y : Read (A3 := A3) R.toRealDat F.lv2 X0} (Z : ReadL R F X0 Y)

theorem GlobalTheory.Mem.R3.MjModel.exists_tied {cG : G0 R.Pg D.R.r ≃* G0g D.nd} (hP : Pins R F cG) (hH : Holds R F) (Xd : DivX D) :
    ∃ X : DivX D, X.geo = Xd.geo ∧ X.MjH = mjH Z ∧ ∃ JM, MjHTie D A3.A X (A3.indefDown (s0Of R F)) Z.jW JM := by sorry
