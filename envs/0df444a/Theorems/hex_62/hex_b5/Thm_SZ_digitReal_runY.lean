-- Prove2me | Theorems.hex_62.hex_b5.Thm_SZ_digitReal_runY
-- name    : SZ.digitReal_runY
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-25T03:14:53.325913+00:00
-- url     : https://prove2.me/theorems/62b5624b-743b-4d47-b0f3-7b3cad427863
-- title:
--   SZ: digit Real run Y
-- statement:
--   The SZ construction uses the digit Real run Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/rwst/Square-Roots/blob/e3184902f13967b9f20f37244b3d1c30610ca846/SZ/CoverTree.lean#L926-L930
-- source:
--   https://github.com/rwst/Square-Roots/blob/e3184902f13967b9f20f37244b3d1c30610ca846/SZ/CoverTree.lean#L926-L930

import Definitions.hex_ae.hex_e9.Def_SZ_SqrtThree
import Mathlib.Algebra.AlgebraicCard
import Mathlib.SetTheory.Cardinal.Continuum
import Definitions.hex_cf.hex_c5.Def_SZ_CoverTree
set_option autoImplicit false
open SZ
open Filter Topology

theorem SZ.digitReal_runY {s₀ : ℤ × ℤ} {d : ℕ → ℤ × ℤ} (hrun : IsRun s₀ d) :
    digitReal 3 (runY d) = 1 - digitReal 3 (fun i => (d i).2) := by sorry
