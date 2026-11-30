-- Prove2me | Theorems.hex_b4.hex_3f.Thm_GlobalTheory_RelIndexCompact_relIndex_ne_zero_of_compact_open
-- name    : GlobalTheory.RelIndexCompact.relIndex_ne_zero_of_compact_open
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:45:13.746517+00:00
-- url     : https://prove2.me/theorems/b43ff2c1-cbcb-51a0-b860-477ef7f3c7fb
-- title:
--   Rel Index Compact: rel Index ne zero of compact open
-- statement:
--   The Rel Index Compact construction uses the rel Index ne zero of compact open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexNeZeroOfCompactOpen.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexNeZeroOfCompactOpen.lean#L8-L14

import Mathlib
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Definitions.hex_46.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexNeZeroOfCompactOpen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LKCount
open scoped Classical
open GlobalTheory GlobalTheory.RelIndexCompact

theorem GlobalTheory.RelIndexCompact.relIndex_ne_zero_of_compact_open {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {K L : Subgroup G} (hL : IsCompact (L : Set G))
    (hK : IsOpen (K : Set G)) : K.relIndex L ≠ 0 := by sorry
