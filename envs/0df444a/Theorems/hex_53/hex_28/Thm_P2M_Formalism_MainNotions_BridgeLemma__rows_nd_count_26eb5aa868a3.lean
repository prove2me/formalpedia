-- Prove2me | Theorems.hex_53.hex_28.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_nd_count_26eb5aa868a3
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_nd_count_26eb5aa868a3
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:00:09.679604+00:00
-- url     : https://prove2.me/theorems/5328ec1a-d358-5251-8e7d-90f28e1bfb52
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows nd count 26eb5aa868a3: P2 M Formalism Main Notions Bridge Lemma  rows nd count 26eb5aa868a3
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows nd count 26eb5aa868a3 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows nd count 26eb5aa868a3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsND.lean#L157-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsND.lean#L157-L189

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_nd_count_26eb5aa868a3 (h : rows_Hyps Y C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm q) (s : ℕ) (hs : 2 ≤ s)
    (hsk : s ≤ D.R.k) (x y : GramM D) (gx : wordPairGramGood X u u' large₂ c x) (gy : wordPairGramGood X u u' large₂ c y)
    (S' : Finset (D.s.Pair u u'))
    (hS : ∀ p ∈ S', clsND X s p ∧ ZEquiv (termGramMatrix X (D.s.pfst p)) x ∧ ZEquiv (termGramMatrix X (D.s.psnd p)) y) :
    ∑ p ∈ S', X.wRow p ≤ massRows D Y.F0 Y.what₂ * wordSublatticeTripleBound D large₂ u c x y s (rows_DeZ D u u' s x y) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_nd_count» := P2M_Formalism_MainNotions_BridgeLemma__rows_nd_count_26eb5aa868a3
