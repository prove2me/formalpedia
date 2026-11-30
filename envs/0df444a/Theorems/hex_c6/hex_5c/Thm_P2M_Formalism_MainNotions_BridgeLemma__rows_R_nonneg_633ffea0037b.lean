-- Prove2me | Theorems.hex_c6.hex_5c.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_R_nonneg_633ffea0037b
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_R_nonneg_633ffea0037b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T09:00:09.093129+00:00
-- url     : https://prove2.me/theorems/c65ce051-879a-52f3-b2da-7c3d462b8e53
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows R nonneg 633ffea0037b: P2 M Formalism Main Notions Bridge Lemma  rows R nonneg 633ffea0037b
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows R nonneg 633ffea0037b construction uses the P2 M Formalism Main Notions Bridge Lemma  rows R nonneg 633ffea0037b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsND.lean#L292-L307
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsND.lean#L292-L307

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_R_nonneg_633ffea0037b (h : rows_Hyps Y C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm q) (s : ℕ) :
    0 ≤ rows_R D large₂ u u' c Ch δ s := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_R_nonneg» := P2M_Formalism_MainNotions_BridgeLemma__rows_R_nonneg_633ffea0037b
