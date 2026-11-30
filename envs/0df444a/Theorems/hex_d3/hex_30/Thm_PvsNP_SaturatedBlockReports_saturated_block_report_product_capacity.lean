-- Prove2me | Theorems.hex_d3.hex_30.Thm_PvsNP_SaturatedBlockReports_saturated_block_report_product_capacity
-- name    : PvsNP.SaturatedBlockReports.saturated_block_report_product_capacity
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T06:58:24.068777+00:00
-- url     : https://prove2.me/theorems/d3305803-c595-4a19-bca8-16d8b8931445
-- title:
--   Saturated diagonal anchors force a product number of independent block reports
-- statement:
--   In a finite product of blocks, assume that every repetition of an anchor payload is accepted, and changing any one block of that input to a different payload forces rejection. If exact acceptance depends only on independent reports of the blocks, their joint range contains at least the number of anchors raised to the number of blocks.
-- source:
--   A product range bound for independent reports of saturated cofactor blocks in exact circuit minimization.

import Mathlib

set_option autoImplicit false

theorem PvsNP.SaturatedBlockReports.saturated_block_report_product_capacity {Block Payload : Type}
    [Fintype Block] [DecidableEq Block] [Fintype Payload] [DecidableEq Payload]
    {Report : Block → Type} [∀ i, DecidableEq (Report i)]
    (accepted : (Block → Payload) → Prop) (anchors : Finset Payload)
    (diagonal : ∀ a ∈ anchors, accepted (fun _ => a))
    (oneChange : ∀ a ∈ anchors, ∀ i (other : Payload), other ≠ a →
      ¬accepted (Function.update (fun _ => a) i other))
    (report : ∀ i, Payload → Report i)
    (determines : ∀ x y, (∀ i, report i (x i) = report i (y i)) → (accepted x ↔ accepted y)) :
    anchors.card ^ Fintype.card Block ≤
      (Finset.univ.image (fun x : Block → Payload => fun i => report i (x i))).card := by sorry
