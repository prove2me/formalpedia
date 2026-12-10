-- Prove2me | Theorems.hex_4d.hex_ea.Thm_GlobalTheory_Mem_Top_Bl_Model3_mj_same
-- name    : GlobalTheory.Mem.Top.Bl.Model3.mj_same
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T15:03:22.024399+00:00
-- url     : https://prove2.me/theorems/4dea6ec8-13ea-5fd8-aab1-4f6d27b3ddc9
-- title:
--   Model3: mj same
-- statement:
--   The Model3 construction uses the mj same property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemNonzeroPlacesOfResidueChar.lean#L49-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemNonzeroPlacesOfResidueChar.lean#L49-L63

import Mathlib
import Definitions.hex_f0.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonzeroPlacesOverPrimes
import Definitions.hex_26.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepColWPinned
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_ad.hex_4f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemNonzeroPlacesOfResidueChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.Model3
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top.GroupRetwisting NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {Z : w.Lt} {Wt : Set B.places.Pl} {p0 : BaseLevelRowSide (w.D Z)}
open Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T' : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T' D.R.m} {Ks : Type}
  [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat3 D A3 Ks} {F : Face3 D A3} {X0 : BaseLevelRowSide D}
  {Y : R3.Read (A3 := A3) R.toRealDat F.lv2 X0}

theorem GlobalTheory.Mem.Top.Bl.Model3.mj_same (Z : R3.ReadL R F X0 Y) {X X' : DivX D} (h : MjAre Z X) (h' : MjAre Z X') (i : Fin D.R.m) :
    ∃ e : (X.MjH (i.1 + 1)).V ≃ₗ[D.what₂.LL] (X'.MjH (i.1 + 1)).V, (∀ x, X'.jM _ (e x) = X.jM _ x) ∧
      ∀ x, e x ∈ (X'.MjH (i.1 + 1)).L ↔ x ∈ (X.MjH (i.1 + 1)).L := by sorry
