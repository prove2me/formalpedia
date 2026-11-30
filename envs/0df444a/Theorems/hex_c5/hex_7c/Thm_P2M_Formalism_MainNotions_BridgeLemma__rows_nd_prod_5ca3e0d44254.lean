-- Prove2me | Theorems.hex_c5.hex_7c.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_nd_prod_5ca3e0d44254
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_nd_prod_5ca3e0d44254
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:00:09.143132+00:00
-- url     : https://prove2.me/theorems/c57c1479-e41a-5ae1-a3f5-98d57a1fd05e
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows nd prod 5ca3e0d44254: P2 M Formalism Main Notions Bridge Lemma  rows nd prod 5ca3e0d44254
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows nd prod 5ca3e0d44254 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows nd prod 5ca3e0d44254 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsND.lean#L191-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsND.lean#L191-L276

import Definitions.hex_f4.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsLab
import Definitions.hex_07.hex_1f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsND
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
variable {C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm : ℝ} {q : ℕ}

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_nd_prod_5ca3e0d44254 (h : rows_Hyps Y C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm q) (s : ℕ) (hs : 2 ≤ s)
    (hq2 : 4 * (c * D.R.k) + 4 * pairCountExponent D c s + 4 * (c * (D.R.rS : ℝ) ^ 2) + C2 * (D.R.m : ℝ) ^ 2 / 2 +
      12 * ((D.R.rS : ℝ) + 1) ^ 2 ≤ (q : ℝ) / ((D.R.rS : ℝ) + 1))
    (x y : GramM D) (gx : wordPairGramGood X u u' large₂ c x) (gy : wordPairGramGood X u u' large₂ c y) :
    wordSublatticeTripleBound D large₂ u c x y s (rows_DeZ D u u' s x y) *
        (rows_al D large₂ u u' c C2 Ch δ q x * rows_al D large₂ u u' c C2 Ch δ q y) ≤
      rows_R D large₂ u u' c Ch δ s * (sizeZ D large₂.sc.b Ch x ^ (-(12 * ((D.R.rS : ℝ) + 1) ^ 2)) *
        sizeZ D large₂.sc.b Ch y ^ (-(12 * ((D.R.rS : ℝ) + 1) ^ 2))) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_nd_prod» := P2M_Formalism_MainNotions_BridgeLemma__rows_nd_prod_5ca3e0d44254
