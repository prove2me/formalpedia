-- Prove2me | Theorems.hex_a8.hex_34.Thm_LateralTheory_CohomologicalPurity_LeafSpanPf_span_of_subsingleton
-- name    : LateralTheory.CohomologicalPurity.LeafSpanPf.span_of_subsingleton
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:32:27.571488+00:00
-- url     : https://prove2.me/theorems/a8341e26-b070-5461-b2b2-02e3eda0f706
-- title:
--   Leaf Span Pf: span of subsingleton
-- statement:
--   The Leaf Span Pf construction uses the span of subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafSpanPf.lean#L8-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafSpanPf.lean#L8-L40

import Definitions.hex_83.hex_99.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartCut
import Definitions.hex_c7.hex_81.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSpanPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.LeafSpanPf

theorem LateralTheory.CohomologicalPurity.LeafSpanPf.span_of_subsingleton {R P B ι : Type} [CommRing R] [CommRing P] [CommRing B] [Algebra R P]
    [Algebra R B] [Algebra P B] [IsScalarTower R P B] [Subsingleton Ω[B⁄P]] (z : ι → P)
    (hz : Submodule.span P (Set.range fun i => KaehlerDifferential.D R P (z i)) = ⊤) :
    Submodule.span B (Set.range fun i => KaehlerDifferential.D R B (algebraMap P B (z i))) = ⊤ := by sorry
