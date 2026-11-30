-- Prove2me | Theorems.hex_c1.hex_b2.Thm_Formalism_MainNotions_ColumnSystems_Pf_restFirstRows_of
-- name    : Formalism.MainNotions.ColumnSystems.Pf.restFirstRows_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:23:21.115197+00:00
-- url     : https://prove2.me/theorems/c1b21277-e908-58d2-b72a-77aaa10826d4
-- title:
--   Pf: rest First Rows of
-- statement:
--   The Pf construction uses the rest First Rows of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/RestCountUpOfSTop.lean#L99-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/RestCountUpOfSTop.lean#L99-L108

import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
import Definitions.hex_8c.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RestCountUpOfSTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Function
variable {s r : ℕ}

theorem Formalism.MainNotions.ColumnSystems.Pf.restFirstRows_of (h : RestSTopRows) : RestFirstRows := by sorry
