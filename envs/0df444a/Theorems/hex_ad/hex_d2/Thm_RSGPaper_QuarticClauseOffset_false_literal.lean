-- Prove2me | Theorems.hex_ad.hex_d2.Thm_RSGPaper_QuarticClauseOffset_false_literal
-- name    : RSGPaper.QuarticClauseOffset.false_literal
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T11:07:30.213679+00:00
-- url     : https://prove2.me/theorems/add22b28-1f43-5a25-858f-94a6335190ec
-- title:
--   Contracted-span membership for a false literal
-- statement:
--   If the normalized assignment makes a signed literal false, its data offset belongs to the span of mixed third derivatives contracted against that literal. The core score vanishes and the auxiliary guard supplies the remaining membership condition.
-- source:
--   S. Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2, Theorem 5.2 and Appendix B. https://hexagonmath.org/2611.01261v2

import Definitions.hex_f3.hex_7d.Def_rsg_quartic_interface

set_option autoImplicit false

theorem RSGPaper.QuarticClauseOffset.false_literal :
∀ {side : ℕ} (p : RSGPaper.QuarticSliceRead.Potential side),
  RSGPaper.QuarticDataTensor.HomogeneousBound p →
    RSGPaper.QuarticFixedRows.Constrained p →
      (∀ (S : Finset (Fin (RSGPaper.QuarticChannelLayout.dataWidth side))),
          p S ≠ 0 → Set.InjOn (RSGPaper.QuarticLiteralDirection.group side) ↑S) →
        ∀ (slot : RSGPaper.QuarticChannelLayout.Slot side) (negative : Bool),
          (have u := RSGPaper.QuarticLiteralDirection.literal slot negative;
            ∀
              (ℓ :
                RSGPaper.QuarticLiteralDirection.Data side →ₗ[RSGPaper.BooleanMonomials.Bit]
                  RSGPaper.BooleanMonomials.Bit)
              (ann : RSGPaper.QuarticAuxJoint.Ann u ℓ) (x : RSGPaper.QuarticLiteralDirection.Position side),
              RSGPaper.QuarticAuxSlope.measured p u ℓ ((RSGPaper.QuarticProjectedData.read side) x) +
                  (RSGPaper.QuarticAuxJoint.row u ℓ ann)
                    (RSGPaper.QuarticJointGuards.delta (RSGPaper.QuarticLiteralDirection.a u)
                      (RSGPaper.QuarticLiteralDirection.firstProfile side) x) =
                0) →
            (RSGPaper.QuarticAssignmentRead.assignment p slot + if negative = Bool.true then 1 else 0) = 0 →
              RSGPaper.QuarticClauseOffset.offset p (RSGPaper.QuarticLiteralDirection.literal slot negative) ∈
                RSGPaper.QuarticCoreHyperplane.contracted p (RSGPaper.QuarticLiteralDirection.literal slot negative) := by sorry
