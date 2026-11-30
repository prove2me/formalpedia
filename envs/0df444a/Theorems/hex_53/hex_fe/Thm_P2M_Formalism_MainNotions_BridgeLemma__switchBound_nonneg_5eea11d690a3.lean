-- Prove2me | Theorems.hex_53.hex_fe.Thm_P2M_Formalism_MainNotions_BridgeLemma__switchBound_nonneg_5eea11d690a3
-- name    : P2M_Formalism_MainNotions_BridgeLemma__switchBound_nonneg_5eea11d690a3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:29:43.46313+00:00
-- url     : https://prove2.me/theorems/53fe59e2-a358-535f-a418-eaf87a1d6eab
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  switch Bound nonneg 5eea11d690a3: P2 M Formalism Main Notions Bridge Lemma  switch Bound nonneg 5eea11d690a3
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  switch Bound nonneg 5eea11d690a3 construction uses the P2 M Formalism Main Notions Bridge Lemma  switch Bound nonneg 5eea11d690a3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsOneD.lean#L21-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsOneD.lean#L21-L27

import Definitions.hex_1d.hex_d8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneC
import Definitions.hex_a0.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneD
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

theorem P2M_Formalism_MainNotions_BridgeLemma__switchBound_nonneg_5eea11d690a3 (h : rows_Hyps Y C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm q) {Z : GramM D}
    (hZ : wordPairGramGood X u u' large₂ c Z) : 0 ≤ wordPairSwapBound D large₂ u u' c Z := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«switchBound_nonneg» := P2M_Formalism_MainNotions_BridgeLemma__switchBound_nonneg_5eea11d690a3
