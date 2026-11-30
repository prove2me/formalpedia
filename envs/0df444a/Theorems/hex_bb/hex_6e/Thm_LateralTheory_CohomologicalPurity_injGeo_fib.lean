-- Prove2me | Theorems.hex_bb.hex_6e.Thm_LateralTheory_CohomologicalPurity_injGeo_fib
-- name    : LateralTheory.CohomologicalPurity.injGeo_fib
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:29:33.026524+00:00
-- url     : https://prove2.me/theorems/bb6e8bd2-6240-56f8-af2f-44e00fd3e279
-- title:
--   Cohomological Purity: inj Geo fib
-- statement:
--   The Cohomological Purity construction uses the inj Geo fib property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafInjGeoPf.lean#L8-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafInjGeoPf.lean#L8-L23

import Definitions.hex_6a.hex_6f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafExcSheafCut
import Definitions.hex_4e.hex_0f.Def_Development_EtaleCohomology_CohomologicalPurity_LeafInjGeoPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.CohomologicalPurity

theorem LateralTheory.CohomologicalPurity.injGeo_fib {X' X Z : Scheme.{0}} (f : X' ⟶ X) (ι' : Z ⟶ X') (ι : Z ⟶ X)
    (hp : IsPullback ι' (𝟙 Z) f ι) :
    pullback.fst (pullback.fst f f ≫ f) ι ≫ pullback.fst f f =
      pullback.fst (pullback.fst f f ≫ f) ι ≫ pullback.snd f f := by sorry
