-- Prove2me | Theorems.hex_8c.hex_fb.Thm_Formalism_L2_Indef_Tree_ArchimedeanLeafBounds_Cuts_leafMeans_iff
-- name    : Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts.leafMeans_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:16:29.670091+00:00
-- url     : https://prove2.me/theorems/8cfb8292-01d3-53f2-931b-daf9a3035502
-- title:
--   Cuts: leaf Means iff
-- statement:
--   The Cuts construction uses the leaf Means iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/LeafMeans/LeafMeans.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LeafBounds/LeafMeans/LeafMeans.lean#L15-L18

import Definitions.hex_50.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_OnObjOf3XEq
import Definitions.hex_a6.hex_f4.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_LeafMeansFree
import Definitions.hex_f7.hex_2d.Def_Development_WeilBound_SupplementaryPages_FaceFrameMatrix
import Definitions.hex_b3.hex_18.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_LeafMeans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Finset
open Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR.Links Formalism.IndefR.Obj
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.Indef.Tree.ArchimedeanLeafBounds Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type}
  {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts.leafMeans_iff (R : RealDat3 D A3 Ks) (F : Face3 D A3) (I : OnIn R.toRealDat) (J : SlopeArithmeticParameters R.toRealDat)
    (hd : NeZero D.host.d) (Ca Cb : ℝ) (j : Fin D.R.m) :
    LeafMeans Ca Cb (faceLiftFactor R F I J hd j) ↔
      SlopeMeansBounds (J.X j) (J.sl j) (faceLiftFactor R F I J hd j).T (faceLiftPage R F I J hd).LL0 (faceLiftFactor R F I J hd j).U (J.E0 j) (J.cc j) (J.Qcc j) Ca Cb := by sorry
