-- Prove2me | Theorems.hex_50.hex_95.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_wP_sum_f489c667fdf1
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_wP_sum_f489c667fdf1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:55:51.884288+00:00
-- url     : https://prove2.me/theorems/5095ae74-b668-5406-bd3c-e29a788d0025
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows w P sum f489c667fdf1: P2 M Formalism Main Notions Bridge Lemma  rows w P sum f489c667fdf1
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows w P sum f489c667fdf1 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows w P sum f489c667fdf1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsND.lean#L309-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsND.lean#L309-L322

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_wP_sum_f489c667fdf1 (hdim : 0 < dimPi (hc := D.hcW) u) (S : Finset (D.s.Pair u u')) :
    ∑ p ∈ S, wP X p = dimPi (hc := D.hcW) u * ∑ p ∈ S, X.wRow p *
      (aT X (D.s.pfst p) / Real.sqrt (dimPi (hc := D.hcW) u) * (aT X (D.s.psnd p) / Real.sqrt (dimPi (hc := D.hcW) u))) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_wP_sum» := P2M_Formalism_MainNotions_BridgeLemma__rows_wP_sum_f489c667fdf1
