-- Prove2me | Theorems.hex_b8.hex_e6.Thm_LateralTheory_DivDb_ProjPf_minpoly_eq
-- name    : LateralTheory.DivDb.ProjPf.minpoly_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:50:27.376162+00:00
-- url     : https://prove2.me/theorems/b8e6db06-bc2e-5d85-829e-6e7ece8fcb6e
-- title:
--   Proj Pf: minpoly eq
-- statement:
--   The Proj Pf construction uses the minpoly eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ProjPf.lean#L21-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/ProjPf.lean#L21-L37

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

theorem LateralTheory.DivDb.ProjPf.minpoly_eq (X : LateralTheory.DivDb.Mat C N) (e : Fin n → C) (he : Function.Injective e)
    (hD : LateralTheory.DivDb.Deg n X) (hr : ∀ i, X.charpoly.IsRoot (e i)) :
    minpoly C X = ∏ k, (Polynomial.X - Polynomial.C (e k)) := by sorry
