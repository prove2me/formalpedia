-- Prove2me | Theorems.hex_6f.hex_b7.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_CK_nonneg_50ce333a885f
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_CK_nonneg_50ce333a885f
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:28:27.105127+00:00
-- url     : https://prove2.me/theorems/6fb730e7-8533-5bfa-b0bd-46213ad76403
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows CK nonneg 50ce333a885f: P2 M Formalism Main Notions Bridge Lemma  rows CK nonneg 50ce333a885f
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows CK nonneg 50ce333a885f construction uses the P2 M Formalism Main Notions Bridge Lemma  rows CK nonneg 50ce333a885f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsDeg.lean#L52-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsDeg.lean#L52-L53

import Definitions.hex_d8.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsNDF
import Definitions.hex_03.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDeg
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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_CK_nonneg_50ce333a885f (D : D7) (Ca : ℝ) : 0 ≤ (Ca / D.R.k) ^ (D.R.k * D.R.f) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_CK_nonneg» := P2M_Formalism_MainNotions_BridgeLemma__rows_CK_nonneg_50ce333a885f
