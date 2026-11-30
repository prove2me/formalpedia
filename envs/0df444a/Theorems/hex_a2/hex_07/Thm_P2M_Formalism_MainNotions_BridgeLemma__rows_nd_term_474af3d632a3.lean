-- Prove2me | Theorems.hex_a2.hex_07.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_nd_term_474af3d632a3
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_nd_term_474af3d632a3
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:55:52.966906+00:00
-- url     : https://prove2.me/theorems/a2076cbf-92dd-52fb-961b-370e37d36692
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows nd term 474af3d632a3: P2 M Formalism Main Notions Bridge Lemma  rows nd term 474af3d632a3
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows nd term 474af3d632a3 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows nd term 474af3d632a3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsND.lean#L134-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsND.lean#L134-L149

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_nd_term_474af3d632a3 (h : rows_Hyps Y C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm q) (t : D.s.Term u u')
    (hG : D.s.Gterm t ≠ 0) (hrel : D.s.relevant t) :
    aT X t / Real.sqrt (dimPi (hc := D.hcW) u) ≤ rows_al D large₂ u u' c C2 Ch δ q (termReducedGramMatrix Y h.hH h.hHH t) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_nd_term» := P2M_Formalism_MainNotions_BridgeLemma__rows_nd_term_474af3d632a3
