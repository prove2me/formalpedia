-- Prove2me | Theorems.hex_56.hex_4f.Thm_Formalism_MainNotions_G_CmpJ_CmpUpMu_val_of
-- name    : Formalism.MainNotions.G.CmpJ.CmpUpMu.val_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:46:56.17729+00:00
-- url     : https://prove2.me/theorems/564f2b41-0d95-5753-8eae-189d42da6a17
-- title:
--   Cmp Up Mu: val of
-- statement:
--   The Cmp Up Mu construction uses the val of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/ComparisonZeroWeightBase.lean#L313-L332
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/ComparisonZeroWeightBase.lean#L313-L332

import Definitions.hex_42.hex_23.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageEq
import Definitions.hex_e8.hex_f0.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageOfSurj
import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_bd.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_ComparisonZeroWeightBase
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.BasicNotions NumberField
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.L2.G.Cmp
variable {D : D7} (c : LatCmp D) (Tw : TwForms D) (u : D.what₂.Word) (μ : D.what₂.Tup) (w : D.what₂.places.Pl)
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w))
variable {c Tw u μ w h} {Fl : Fills (D.gat u w h)} {Lv : Levels Fl}

theorem Formalism.MainNotions.G.CmpJ.CmpUpMu.val_of (S : CmpUpMu c Tw u μ w h Lv) (j : ℕ) (hj : j ≤ D.R.m)
    (hint : Submodule.span (D.gat u w h).O (S.cmp j '' (((Tw.fm u μ).lat j).L : Set ((Tw.fm u μ).lat j).V)) = Lv.Int j)
    (hs : ValScalar c u w h) (hf : LocFree Tw u μ w j) (y : ((Tw.fm u μ).lat j).V) (s : ℝ)
    (hv : vGeLat (D.gat u w h) (Lv.Int j) (S.cmp j y) s) : WeilJacquetShalikaLaw.VGe D w ((Tw.fm u μ).lat j).L y s := by sorry
