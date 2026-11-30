-- Prove2me | Theorems.hex_bd.hex_0e.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_rDD_nonneg_e898063cccae
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_rDD_nonneg_e898063cccae
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:55:54.347268+00:00
-- url     : https://prove2.me/theorems/bd0e5b06-a94d-5c5a-8019-00a99846c4d2
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows r DD nonneg e898063cccae: P2 M Formalism Main Notions Bridge Lemma  rows r DD nonneg e898063cccae
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows r DD nonneg e898063cccae construction uses the P2 M Formalism Main Notions Bridge Lemma  rows r DD nonneg e898063cccae property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsND.lean#L67-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsND.lean#L67-L68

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_rDD_nonneg_e898063cccae (D : D7) (w : D.what₂.Word) : 0 ≤ rDD D w := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_rDD_nonneg» := P2M_Formalism_MainNotions_BridgeLemma__rows_rDD_nonneg_e898063cccae
