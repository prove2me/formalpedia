-- Prove2me | Theorems.hex_83.hex_de.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_Dr_le_HHZ_a5b4462bf2dd
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_Dr_le_HHZ_a5b4462bf2dd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:28:53.03808+00:00
-- url     : https://prove2.me/theorems/83de0b2b-deb5-5f70-b0be-41be4d21958d
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows Dr le HHZ a5b4462bf2dd: P2 M Formalism Main Notions Bridge Lemma  rows Dr le HHZ a5b4462bf2dd
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows Dr le HHZ a5b4462bf2dd construction uses the P2 M Formalism Main Notions Bridge Lemma  rows Dr le HHZ a5b4462bf2dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsKB.lean#L32-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsKB.lean#L32-L79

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_Dr_le_HHZ_a5b4462bf2dd (D : D7) (large₂ : SizeData₂ D) (hrd : 0 < D.host.rdE) (hr : 1 ≤ D.R.rS) {c : ℝ} (hc1 : 1 ≤ c) (Z : GramM D) :
    ∏ τ, max 1 (absDl D Z D.R.rS τ ^ 2) ≤ HHZ D large₂.sc.b c Z := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_Dr_le_HHZ» := P2M_Formalism_MainNotions_BridgeLemma__rows_Dr_le_HHZ_a5b4462bf2dd
