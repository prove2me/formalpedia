-- Prove2me | Theorems.hex_51.hex_47.Thm_LateralTheory_E_CorePf2_range_closed
-- name    : LateralTheory.E.CorePf2.range_closed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:06:57.580827+00:00
-- url     : https://prove2.me/theorems/5147705e-a220-5f00-9a42-6eccf0a10f7a
-- title:
--   Core Pf2: range closed
-- statement:
--   The Core Pf2 construction uses the range closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IsClosedImmersionOfCover.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IsClosedImmersionOfCover.lean#L27-L30

import Definitions.hex_7c.hex_1e.Def_Development_EtaleCohomology_EtaleSheaves_CorePf
import Definitions.hex_f5.hex_9a.Def_Development_EtaleCohomology_EtaleSheaves_IsClosedImmersionOfCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open LateralTheory LateralTheory.E LateralTheory.E.CorePf2

theorem LateralTheory.E.CorePf2.range_closed {S X₁ P : Scheme.{0}} (p₁ : X₁ ⟶ S) [IsProper p₁] (q : P ⟶ S) {V : Scheme.{0}}
    (γ : V ⟶ pullback p₁ q) : IsClosed (Set.range (γ.imageι ≫ pullback.snd p₁ q)) := by sorry
