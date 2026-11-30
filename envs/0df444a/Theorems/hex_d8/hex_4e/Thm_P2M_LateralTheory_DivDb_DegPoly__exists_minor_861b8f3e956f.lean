-- Prove2me | Theorems.hex_d8.hex_4e.Thm_P2M_LateralTheory_DivDb_DegPoly__exists_minor_861b8f3e956f
-- name    : P2M_LateralTheory_DivDb_DegPoly__exists_minor_861b8f3e956f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:50:07.557011+00:00
-- url     : https://prove2.me/theorems/d84eccb0-6e4d-5857-b37e-0929ed0d99d6
-- title:
--   P2 M Lateral Theory Div Db Deg Poly  exists minor 861b8f3e956f: P2 M Lateral Theory Div Db Deg Poly  exists minor 861b8f3e956f
-- statement:
--   The P2 M Lateral Theory Div Db Deg Poly  exists minor 861b8f3e956f construction uses the P2 M Lateral Theory Div Db Deg Poly  exists minor 861b8f3e956f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/DegPoly2.lean#L7-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/DegPoly2.lean#L7-L35

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_20.hex_98.Def_Development_EtaleCohomology_DivisorCycles_DegPoly2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.DegPoly₂

theorem P2M_LateralTheory_DivDb_DegPoly__exists_minor_861b8f3e956f {F ι : Type*} [Field F] [Fintype ι] {k : ℕ} (v : Fin k → ι → F)
    (hv : LinearIndependent F v) :
    ∃ l : Fin k → ι, (Matrix.of fun a b => v b (l a)).det ≠ 0 := by sorry

alias «LateralTheory».«DivDb».«DegPoly₂».«exists_minor» := P2M_LateralTheory_DivDb_DegPoly__exists_minor_861b8f3e956f
