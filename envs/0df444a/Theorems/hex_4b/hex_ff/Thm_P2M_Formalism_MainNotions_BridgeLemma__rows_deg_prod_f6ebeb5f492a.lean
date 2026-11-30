-- Prove2me | Theorems.hex_4b.hex_ff.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_deg_prod_f6ebeb5f492a
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_deg_prod_f6ebeb5f492a
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:27:54.957431+00:00
-- url     : https://prove2.me/theorems/4bff0589-509f-5b27-8388-a974b977b3e8
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows deg prod f6ebeb5f492a: P2 M Formalism Main Notions Bridge Lemma  rows deg prod f6ebeb5f492a
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows deg prod f6ebeb5f492a construction uses the P2 M Formalism Main Notions Bridge Lemma  rows deg prod f6ebeb5f492a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsDeg.lean#L233-L329
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsDeg.lean#L233-L329

import Definitions.hex_d8.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDF
import Definitions.hex_03.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDeg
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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_deg_prod_f6ebeb5f492a (h : rows_Hyps Y C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm q) (s : ℕ) (hs : 2 ≤ s)
    (hq2 : 4 * (c * D.R.k) + 4 * pairCountExponent D c s + 4 * (c * (D.R.rS : ℝ) ^ 2) +
      (C2 * (D.R.m : ℝ) ^ 2 + C2 * (D.R.m : ℝ) ^ 4 * 2) / 2 + 12 * ((D.R.rS : ℝ) + 1) ^ 2 ≤ (q : ℝ) / ((D.R.rS : ℝ) + 1))
    (x y : GramM D) (gx : wordPairGramGood X u u' large₂ c x) (gy : wordPairGramGood X u u' large₂ c y) :
    wordSublatticeTripleBound D large₂ u c x y s (rows_DeD D u u' s x y) *
        (rows_alD D large₂ u u' c Ca C2 Ch q x * rows_alD D large₂ u u' c Ca C2 Ch q y) ≤
      rows_RD D large₂ u c Ca C2 Ch s * (sizeZ D large₂.sc.b Ch x ^ (-(12 * ((D.R.rS : ℝ) + 1) ^ 2)) *
        sizeZ D large₂.sc.b Ch y ^ (-(12 * ((D.R.rS : ℝ) + 1) ^ 2))) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_deg_prod» := P2M_Formalism_MainNotions_BridgeLemma__rows_deg_prod_f6ebeb5f492a
