-- Prove2me | Theorems.hex_4b.hex_27.Thm_LateralTheory_DivDb_ProjPf_evb
-- name    : LateralTheory.DivDb.ProjPf.evb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:50:26.141298+00:00
-- url     : https://prove2.me/theorems/4b27d528-28f3-5df6-a4db-343b8c455b00
-- title:
--   Proj Pf: evb
-- statement:
--   The Proj Pf construction uses the evb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ProjPf.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ProjPf.lean#L39-L43

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_53.hex_51.Def_Development_EtaleCohomology_DivisorCycles_ProjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.ProjPf
variable {C : Type} [Field C] {N n : ℕ}

theorem LateralTheory.DivDb.ProjPf.evb (e : Fin n → C) (he : Function.Injective e) (i k : Fin n) :
    (Lagrange.basis Finset.univ e i).eval (e k) = if k = i then 1 else 0 := by sorry
