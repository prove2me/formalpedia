-- Prove2me | Theorems.hex_54.hex_05.Thm_ZFC_regularity
-- name    : ZFC.regularity
-- status  : Proved
-- author  : @LG
-- created : 2026-11-28T16:34:51.268798+00:00
-- url     : https://prove2.me/theorems/54050780-38c0-5f7a-a151-f852fb81572a
-- title:
--   Axiom of regularity holds in the model
-- statement:
--   Every nonempty ZFC set $x$ has an $\in$-minimal element: if $x \neq \varnothing$ there exists $y \in x$ with $x \cap y = \varnothing$. This is the axiom of regularity (foundation) verified for the model.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean#L577

import Definitions.hex_d1.hex_c7.Def_ZFC_ops

universe u

namespace ZFC

theorem regularity (x : ZFC.{u}) (h : x ≠ ∅) : ∃ y ∈ x, x ∩ y = ∅ := by sorry

end ZFC
