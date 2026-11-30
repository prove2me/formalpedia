-- Prove2me | Theorems.hex_8e.hex_26.Thm_RamanujanNested_rollUp_controlled_negative
-- name    : RamanujanNested.rollUp_controlled_negative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:56:00.085977+00:00
-- url     : https://prove2.me/theorems/8e269df3-64a1-4f0b-a8fa-e822767cda6c
-- title:
--   Ramanujan Nested: roll Up controlled negative
-- statement:
--   Packaged together with `rollUp_bounded`: under Lemma 1's hypotheses, every
--   truncation is simultaneously (a) in `[0, r*]` and (b) built from a genuinely
--   nonnegative radicand at every step, i.e. the recursion is well-defined in ℝ
--   throughout, not merely bounded as a side effect of `Real.sqrt`'s totality.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/ControlledNegative.lean#L55-L62
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/ControlledNegative.lean#L55-L62

module
public import Definitions.hex_95.hex_20.Def_RamanujanNested_Bounds
public import Definitions.hex_8c.hex_dc.Def_RamanujanNested_ControlledNegative
set_option autoImplicit true
@[expose] public section
open RamanujanNested

theorem RamanujanNested.rollUp_controlled_negative {A Aneg T : ℝ} (hA : 0 ≤ A) (hAneg : 0 ≤ Aneg)
    (hbound : Aneg ≤ 1 / rStar A) (hT0 : 0 ≤ T) (hTA : T ≤ rStar A) :
    ∀ (d : ℕ) (a : ℕ → ℝ), (∀ k, -Aneg ≤ a k) → (∀ k, a k ≤ A) →
      (0 ≤ rollUp a T d ∧ rollUp a T d ≤ rStar A) ∧
      (0 ≤ 1 + a 1 * rollUp (fun k => a (k + 1)) T d) := by sorry
