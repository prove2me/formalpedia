-- Prove2me | Theorems.hex_bc.hex_d2.Thm_LateralTheory_E_t_E2Cut_reduce
-- name    : LateralTheory.E.t_E2Cut.reduce
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:42:57.045011+00:00
-- url     : https://prove2.me/theorems/bcd2da6c-e303-5764-92f8-db64b2bf7223
-- title:
--   t E2 Cut: reduce
-- statement:
--   The t E2 Cut construction uses the reduce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineHigh.lean#L191-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LineHigh.lean#L191-L198

import Definitions.hex_f7.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_EtaleChapterETwo
import Definitions.hex_92.hex_77.Def_Development_EtaleCohomology_EtaleSheaves_LineHigh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_E2Cut

theorem LateralTheory.E.t_E2Cut.reduce (H : Hyp) (hD : Desc) (hC : Cover) (q : ℕ) (i : ℤ) (A : Type) [CommRing A] [IsLocalRing A] (hq : IsUnit (q : A))
    {P : Scheme.{0}} (p : P ⟶ Spec (CommRingCat.of A)) [QuasiCompact p] [QuasiSeparated p]
    (h : ∀ (Z : Scheme.{0}) (h : Z ⟶ P), IsIntegralHom h → AICSch Z → PB q i (h ≫ p)) : PB q i p := by sorry
