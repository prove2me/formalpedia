-- Prove2me | Theorems.hex_a4.hex_dd.Thm_LateralTheory_CohomologicalPurity_LeafSpanPf_key
-- name    : LateralTheory.CohomologicalPurity.LeafSpanPf.key
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:32:29.299605+00:00
-- url     : https://prove2.me/theorems/a4ddc9fe-3a81-5eed-bdec-9f3da5269be6
-- title:
--   Leaf Span Pf: key
-- statement:
--   The Leaf Span Pf construction uses the key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafSpanPf.lean#L79-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafSpanPf.lean#L79-L130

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
open KaehlerDifferential

theorem LateralTheory.CohomologicalPurity.LeafSpanPf.key {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (I : Ideal A) {e d : ℕ}
    (x : Fin d → A) (y : Fin e → A) (f : A) (hx : ∀ j, x j ∈ I)
    (hfI : ∀ a ∈ I, f * a ∈ Ideal.span (Set.range x))
    (hspan : Submodule.span (A ⧸ I) (Set.range fun k => D R (A ⧸ I) (Ideal.Quotient.mk I (y k))) = ⊤)
    (ω : Ω[A⁄R]) :
    f • ω ∈ Submodule.span A (Set.range fun k => D R A (Sum.elim x y k)) ⊔ I • ⊤ := by sorry
