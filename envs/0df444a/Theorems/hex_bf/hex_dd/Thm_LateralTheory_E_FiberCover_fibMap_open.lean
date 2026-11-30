-- Prove2me | Theorems.hex_bf.hex_dd.Thm_LateralTheory_E_FiberCover_fibMap_open
-- name    : LateralTheory.E.FiberCover.fibMap_open
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:53:23.915793+00:00
-- url     : https://prove2.me/theorems/bfddbb16-c011-578f-bc27-cd4387ff1dd9
-- title:
--   Fiber Cover: fib Map open
-- statement:
--   The Fiber Cover construction uses the fib Map open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FibMapRange.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FibMapRange.lean#L15-L17

import Definitions.hex_49.hex_95.Def_Development_EtaleCohomology_EtaleSheaves_LineOneCut
import Definitions.hex_a4.hex_6b.Def_Development_EtaleCohomology_EtaleSheaves_FibMapRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut
open LateralTheory LateralTheory.E LateralTheory.E.FiberCover
open LateralTheory.E.LineOneCut

theorem LateralTheory.E.FiberCover.fibMap_open {A : Type} [CommRing A] [IsLocalRing A] {U Z : Scheme.{0}} (p : Z ⟶ Spec (CommRingCat.of A)) (ι : U ⟶ Z)
    [IsOpenImmersion ι] : IsOpenImmersion (fibMap p ι) := by sorry
