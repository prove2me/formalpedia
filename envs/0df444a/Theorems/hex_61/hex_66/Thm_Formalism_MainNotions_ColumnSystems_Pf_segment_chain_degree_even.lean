-- Prove2me | Theorems.hex_61.hex_66.Thm_Formalism_MainNotions_ColumnSystems_Pf_segment_chain_degree_even
-- name    : Formalism.MainNotions.ColumnSystems.Pf.segment_chain_degree_even
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:15:51.322058+00:00
-- url     : https://prove2.me/theorems/6166bd13-5d2c-56cb-8d0a-180e09c157f1
-- title:
--   Pf: segment chain degree even
-- statement:
--   The Pf construction uses the segment chain degree even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SegmentChainDegreeEven.lean#L62-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SegmentChainDegreeEven.lean#L62-L69

import Definitions.hex_4f.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KLettersDegEven
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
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

theorem Formalism.MainNotions.ColumnSystems.Pf.segment_chain_degree_even (p : ℕ) (S : SegData s) (aTop : Fin s → ℕ) (b : SegBlock s r) (x : Fin (2 * s + 1)) (i : Fin s)
    (hx : x.val = 2 * i.val) : (segChain p S aTop b).deg x = if i.val < S.sigma then b.w i else b.o i := by sorry
