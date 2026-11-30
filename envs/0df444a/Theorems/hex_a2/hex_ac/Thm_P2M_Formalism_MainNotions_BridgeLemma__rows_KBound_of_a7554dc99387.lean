-- Prove2me | Theorems.hex_a2.hex_ac.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_KBound_of_a7554dc99387
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_KBound_of_a7554dc99387
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:33:04.185142+00:00
-- url     : https://prove2.me/theorems/a2ace6ba-3b07-5ece-9d43-c5e022cd9b9c
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows KBound of a7554dc99387: P2 M Formalism Main Notions Bridge Lemma  rows KBound of a7554dc99387
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows KBound of a7554dc99387 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows KBound of a7554dc99387 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsKB.lean#L81-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsKB.lean#L81-L157

import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDegF
import Definitions.hex_cc.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsKB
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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_KBound_of_a7554dc99387 {C' Cl Cg cb Cu cT CT C0 A c : ℝ} (hH : Cnt.Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A)
    (hHH : UnitaryVolumeMass.stHH D large₂ u u' C' Cl Cg cb Cu cT CT C0 A c) (hc1 : 1 ≤ c) (hCT : CT ≤ c) : rows_KBound Y c := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_KBound_of» := P2M_Formalism_MainNotions_BridgeLemma__rows_KBound_of_a7554dc99387
