-- Prove2me | Theorems.hex_59.hex_4e.Thm_GlobalTheory_Mem_Top_Bl_OXModel_lamAre_set
-- name    : GlobalTheory.Mem.Top.Bl.OXModel.lamAre_set
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:23:47.29148+00:00
-- url     : https://prove2.me/theorems/594e7335-3888-51e9-a378-b037d281df13
-- title:
--   OXModel: lam Are set
-- statement:
--   The OXModel construction uses the lam Are set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NotLamAreShift.lean#L53-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NotLamAreShift.lean#L53-L60

import Mathlib
import Definitions.hex_a0.hex_68.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OverIx
import Definitions.hex_a4.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotLamAreShift
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.OXModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top.GroupRetwisting NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type}
  [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat3 D A3 Ks} {F : Face3 D A3} {X0 : BaseLevelRowSide D}
  {Y : R3.Read (A3 := A3) R.toRealDat F.lv2 X0}

theorem GlobalTheory.Mem.Top.Bl.OXModel.lamAre_set (Z : R3.ReadL R F X0 Y) (lab : D.what₂.FT → A3.fam3.base3.Ix)
    (hl : ∀ σ, (∃ c, OverIx Z σ c) → OverIx Z σ (lab σ)) (X : DivX D) (t : GlobalTheory.ShFam.Pad.SurfSt) :
    LamAre Z (t.put (setLam X (lamOf Z lab))) := by sorry
