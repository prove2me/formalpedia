-- Prove2me | Theorems.hex_60.hex_d8.Thm_LateralTheory_CohomologicalPurity_LeafSpanPf_annih
-- name    : LateralTheory.CohomologicalPurity.LeafSpanPf.annih
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:32:29.012719+00:00
-- url     : https://prove2.me/theorems/60d89e12-3bea-5ccd-9f20-ea59dc8297bf
-- title:
--   Leaf Span Pf: annih
-- statement:
--   The Leaf Span Pf construction uses the annih property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafSpanPf.lean#L42-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafSpanPf.lean#L42-L75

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

theorem LateralTheory.CohomologicalPurity.LeafSpanPf.annih {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] [Module.Finite A M]
    (S : Submodule A M) (p : Ideal A) (hp : p.IsPrime) (f : A) (hf : f ∉ p)
    (h : ∀ ω : M, f • ω ∈ S ⊔ p • ⊤) : ∃ g : A, g ∉ p ∧ ∀ ω : M, g • ω ∈ S := by sorry
