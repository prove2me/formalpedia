-- Prove2me | Theorems.hex_78.hex_24.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_ndB_le_b53b1e8e4c7e
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_ndB_le_b53b1e8e4c7e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:27:15.154128+00:00
-- url     : https://prove2.me/theorems/7824204b-8918-5a74-a352-05028c4566ff
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows nd B le b53b1e8e4c7e: P2 M Formalism Main Notions Bridge Lemma  rows nd B le b53b1e8e4c7e
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows nd B le b53b1e8e4c7e construction uses the P2 M Formalism Main Notions Bridge Lemma  rows nd B le b53b1e8e4c7e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsNDn.lean#L115-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsNDn.lean#L115-L151

import Definitions.hex_07.hex_1f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsND
import Definitions.hex_f9.hex_ac.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDn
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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_ndB_le_b53b1e8e4c7e {C' Cl Cg cb Cu cT CT C0 A c Ch δ C : ℝ} (hH : Cnt.Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A)
    (hc : 0 ≤ c) (hcC : c ≤ C) (hC1 : 1 ≤ C) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1)
    (hC : 4 + (c ^ 2 + 2 * max (Ch - c) 0) * (6 * c + 2) ≤ C ^ 2) (s : ℕ) :
    rows_ndB D large₂ u u' c Ch δ s ≤
      LatticeSumBounds.ndRow C D.R.k D.R.m D.R.f s large₂.sc.b (gg D) D.host.v (GamS D large₂) (XiB D large₂ u C) * rDD D u' := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_ndB_le» := P2M_Formalism_MainNotions_BridgeLemma__rows_ndB_le_b53b1e8e4c7e
