-- Prove2me | Theorems.hex_8e.hex_1f.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_nZ_pos_baa115fbe95b
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_nZ_pos_baa115fbe95b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:55:53.217132+00:00
-- url     : https://prove2.me/theorems/8e1f730a-6ffd-51eb-bf23-d6b9c38c0ebf
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows n Z pos baa115fbe95b: P2 M Formalism Main Notions Bridge Lemma  rows n Z pos baa115fbe95b
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows n Z pos baa115fbe95b construction uses the P2 M Formalism Main Notions Bridge Lemma  rows n Z pos baa115fbe95b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsND.lean#L116-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsND.lean#L116-L132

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_nZ_pos_baa115fbe95b (h : rows_Hyps Y C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm q) {Z : GramM D}
    (hZ : wordPairGramGood X u u' large₂ c Z) : 0 < wordPairGramNorm D u u' Z := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_nZ_pos» := P2M_Formalism_MainNotions_BridgeLemma__rows_nZ_pos_baa115fbe95b
