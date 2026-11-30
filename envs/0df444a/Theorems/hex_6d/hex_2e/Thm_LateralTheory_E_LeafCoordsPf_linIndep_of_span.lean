-- Prove2me | Theorems.hex_6d.hex_2e.Thm_LateralTheory_E_LeafCoordsPf_linIndep_of_span
-- name    : LateralTheory.E.LeafCoordsPf.linIndep_of_span
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:32:40.924457+00:00
-- url     : https://prove2.me/theorems/6d2e0a38-66a3-46fd-9cab-6307fc661c3b
-- title:
--   Leaf Coords Pf: lin Indep of span
-- statement:
--   The Leaf Coords Pf construction uses the lin Indep of span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPf.lean#L10-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPf.lean#L10-L30

import Definitions.hex_26.hex_57.Def_Development_EtaleCohomology_EtaleSheaves_LeafChartRingPf
import Definitions.hex_a0.hex_bf.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoordsPf
open LateralTheory.E.LeafChartRingPf
open scoped Pointwise

theorem LateralTheory.E.LeafCoordsPf.linIndep_of_span {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (n : ℕ)
    (hB : Algebra.IsStandardSmoothOfRelativeDimension n A B) (g : B) {ι : Type} [Fintype ι]
    (v : ι → Ω[Localization.Away g⁄A]) (hcard : Fintype.card ι = n)
    (hsp : Submodule.span (Localization.Away g) (Set.range v) = ⊤) :
    LinearIndependent (Localization.Away g) v := by sorry
