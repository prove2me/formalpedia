-- Prove2me | Theorems.hex_6d.hex_cb.Thm_Formalism_IndefR_Obj_fun_of_leaves
-- name    : Formalism.IndefR.Obj.fun_of_leaves
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:17:07.904239+00:00
-- url     : https://prove2.me/theorems/6dcbd5ed-a010-533b-bdb5-9ef0a5ba2726
-- title:
--   Obj: fun of leaves
-- statement:
--   The Obj construction uses the fun of leaves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LeafObjects/FunObj.lean#L138-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LeafObjects/FunObj.lean#L138-L149

import Definitions.hex_ea.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_MirabolicInclusion
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_df.hex_2b.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_FunObj
import Theorems.hex_58.hex_e9.Thm_P2M_Formalism_L2_Indef_Examples__one_wf_bae69f86be42
import Theorems.hex_d3.hex_68.Thm_P2M_Formalism_L2_Indef_Examples__two_wf_0e62dc323dfc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Obj
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.DivisionValues Formalism.IndefR.Links
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
variable (R : RealDat D A Ks) (F : Face D A) (J : FunIn R F)

theorem Formalism.IndefR.Obj.fun_of_leaves (C₀ CH C : ℝ) (wf : (DfB R F).WF) (hD : 0 < (Sb R F).D) (hH0 : (Sb R F).H0)
    (hl1a : (Sb R F).BaseTypeSubspacesMapOntoBothSides) (hl1c : (Sb R F).RowLatticeBoundForBasis) (hXE : ∀ v, IsUnit ((Sb R F).XE v).det)
    (hRR : Submodule.IsLattice D.what₂.LL (Sb R F).RR)
    (hRRw : ∀ w : Pl D.what₂.LL, Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (Sb R F).RR =
      Formalism.HermitianLatticesTheory.localization₂ w.asIdeal (matLat ((Sb R F).ι ((Sb R F).μ w)) ((DfB R F).abelian₂ ((Sb R F).μ w))))
    (hC : 1 ≤ C) (hx : 1 ≤ (F.fc (R.toCx F).zs).Z.x) (hL1 : 1 ≤ Real.log (F.fc (R.toCx F).zs).Z.b)
    (hLx : Real.log (F.fc (R.toCx F).zs).Z.b + Real.log (F.fc (R.toCx F).zs).Z.x ≤
      3 * Real.log (F.fc (R.toCx F).zs).Z.b)
    (hL : FunLeaves R F J C) (hPol : LeafPol (funObjOf R F J) C (F.fc (R.toCx F).zs).Z.x CH (F.fc (R.toCx F).zs).Z.b) :
    R.LFun F C₀ CH := by sorry
