-- Prove2me | Theorems.hex_cc.hex_2b.Thm_Formalism_MainNotions_G_CmpJ_CmpUpMu_cmp_zero
-- name    : Formalism.MainNotions.G.CmpJ.CmpUpMu.cmp_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:16:03.060208+00:00
-- url     : https://prove2.me/theorems/cc2b03a4-7f66-5793-a94c-be02db377a2c
-- title:
--   Cmp Up Mu: cmp zero
-- statement:
--   The Cmp Up Mu construction uses the cmp zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/ComparisonZeroWeightBase.lean#L97-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartComparison/ComparisonZeroWeightBase.lean#L97-L98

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
  (h : GIdx D.host (D.mem u).A.T (D.what₂.places.resChar w)) {Fl : Fills (D.gat u w h)} (Lv : Levels Fl)
variable {c Tw u μ w h Lv}

theorem Formalism.MainNotions.G.CmpJ.CmpUpMu.cmp_zero (S : CmpUpMu c Tw u μ w h Lv) (x : ((D.fm u).lat 0).V) :
    S.cmp 0 (Tw.e0 u μ x) = c.cmp u w h x := by sorry
