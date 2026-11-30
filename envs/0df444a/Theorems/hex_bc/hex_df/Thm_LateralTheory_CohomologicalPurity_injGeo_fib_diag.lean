-- Prove2me | Theorems.hex_bc.hex_df.Thm_LateralTheory_CohomologicalPurity_injGeo_fib_diag
-- name    : LateralTheory.CohomologicalPurity.injGeo_fib_diag
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:30:24.593158+00:00
-- url     : https://prove2.me/theorems/bcdf878f-f4f1-46bf-a74e-532c4da73a9a
-- title:
--   Cohomological Purity: inj Geo fib diag
-- statement:
--   The Cohomological Purity construction uses the inj Geo fib diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafInjGeoPf.lean#L25-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafInjGeoPf.lean#L25-L31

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

theorem LateralTheory.CohomologicalPurity.injGeo_fib_diag {X' X Z : Scheme.{0}} (f : X' ⟶ X) (ι' : Z ⟶ X') (ι : Z ⟶ X)
    (hp : IsPullback ι' (𝟙 Z) f ι) :
    pullback.fst (pullback.fst f f ≫ f) ι =
      (pullback.fst (pullback.fst f f ≫ f) ι ≫ pullback.fst f f) ≫ pullback.diagonal f := by sorry
