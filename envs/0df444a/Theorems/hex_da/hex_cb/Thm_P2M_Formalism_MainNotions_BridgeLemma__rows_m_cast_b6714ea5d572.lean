-- Prove2me | Theorems.hex_da.hex_cb.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_m_cast_b6714ea5d572
-- name    : P2M_Formalism_MainNotions_BridgeLemma__rows_m_cast_b6714ea5d572
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:02:18.365453+00:00
-- url     : https://prove2.me/theorems/dacbd02d-2c74-509b-8df3-52845df23900
-- title:
--   P2 M Formalism Main Notions Bridge Lemma  rows m cast b6714ea5d572: P2 M Formalism Main Notions Bridge Lemma  rows m cast b6714ea5d572
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma  rows m cast b6714ea5d572 construction uses the P2 M Formalism Main Notions Bridge Lemma  rows m cast b6714ea5d572 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsNDn.lean#L58-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/CayleyDegreeNondegeneracy/RowsNDn.lean#L58-L59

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

theorem P2M_Formalism_MainNotions_BridgeLemma__rows_m_cast_b6714ea5d572 (D : D7) : (D.R.m : ℝ) = 2 * (D.R.rS : ℝ) + 2 := by sorry

alias «Formalism».«MainNotions».«BridgeLemma₂».«rows_m_cast» := P2M_Formalism_MainNotions_BridgeLemma__rows_m_cast_b6714ea5d572
