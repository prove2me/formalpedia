-- Prove2me | Theorems.hex_da.hex_b1.Thm_LateralTheory_CohomologicalPurity_ChartCut_shrink_away
-- name    : LateralTheory.CohomologicalPurity.ChartCut.shrink_away
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:32:25.453982+00:00
-- url     : https://prove2.me/theorems/dab11dcc-5dcc-57e3-b0e4-ee1b3cbb2ffc
-- title:
--   Chart Cut: shrink away
-- statement:
--   The Chart Cut construction uses the shrink away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafShrinkPf.lean#L9-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafShrinkPf.lean#L9-L25

import Definitions.hex_83.hex_99.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartCut
import Definitions.hex_fe.hex_3b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafShrinkPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.ChartCut
open RingHom

theorem LateralTheory.CohomologicalPurity.ChartCut.shrink_away {n : ℕ} {R S : Type} [CommRing R] [CommRing S] (ψ : R →+* S) (u v : S)
    (T : Type) [CommRing T] [Algebra S T] [IsLocalization.Away (u * v) T]
    (h : ((algebraMap S (Localization.Away u)).comp ψ).IsStandardSmoothOfRelativeDimension n) :
    ((algebraMap S T).comp ψ).IsStandardSmoothOfRelativeDimension n := by sorry
