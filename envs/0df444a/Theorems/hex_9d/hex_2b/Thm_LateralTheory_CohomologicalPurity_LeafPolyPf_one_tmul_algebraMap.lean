-- Prove2me | Theorems.hex_9d.hex_2b.Thm_LateralTheory_CohomologicalPurity_LeafPolyPf_one_tmul_algebraMap
-- name    : LateralTheory.CohomologicalPurity.LeafPolyPf.one_tmul_algebraMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:32:53.512856+00:00
-- url     : https://prove2.me/theorems/9d2b2090-cf79-55c0-8338-b673abfd90fd
-- title:
--   Leaf Poly Pf: one tmul algebra Map
-- statement:
--   The Leaf Poly Pf construction uses the one tmul algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPolyPf.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafPolyPf.lean#L8-L10

import Definitions.hex_83.hex_99.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChartCut
import Definitions.hex_f1.hex_7b.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPolyPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial TensorProduct
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.LeafPolyPf

theorem LateralTheory.CohomologicalPurity.LeafPolyPf.one_tmul_algebraMap {P S A : Type} [CommRing P] [CommRing S] [CommRing A] [Algebra P S] [Algebra P A]
    (p : P) : (1 : S) ⊗ₜ[P] algebraMap P A p = algebraMap P S p ⊗ₜ[P] (1 : A) := by sorry
