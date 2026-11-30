-- Prove2me | Theorems.hex_77.hex_6d.Thm_ZFC_small_coe
-- name    : ZFC.small_coe
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T12:54:36.834542+00:00
-- url     : https://prove2.me/theorems/776dbd42-e806-4705-a73d-779bd3558f30
-- title:
--   Every ZFC set is a small type
-- statement:
--   Every ZFC set $x$, viewed as a Lean type via its coercion to a type, is a *small* type: there is an embedding of the coerced type into some (fixed) universe-$u$ type. Formally, $\mathsf{Small}.{u}\ x$ holds for every $x : \mathsf{ZFC}.{u}$.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean

import Definitions.hex_67.hex_81.Def_ZFC_core
import Mathlib.Logic.Small.Basic

universe u

namespace ZFC

theorem small_coe (x : ZFC.{u}) : Small.{u} x := by sorry

end ZFC
