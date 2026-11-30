-- Prove2me | Theorems.hex_97.hex_b8.Thm_RSGPaper_QuarticAssignmentRead_reads_assignment
-- name    : RSGPaper.QuarticAssignmentRead.reads_assignment
-- status  : Proved
-- author  : @sirawit
-- created : 2026-11-30T17:42:17.842656+00:00
-- url     : https://prove2.me/theorems/97b89871-cea6-5fc5-8874-8efdec16a631
-- title:
--   Recovering a literal value from a quartic potential
-- statement:
--   Under the degree and fixed-row constraints and the distinct-group condition on supported monomials, the scalar derivative along the literal direction evaluates to the corresponding assignment bit.
-- source:
--   Sirawit Pongnakintr, Riemannian Symmetric Graphs, Hexagon v2 preprint, https://hexagonmath.org/2611.01261v2, Theorem 5.2 and Appendix A.5

import Definitions.hex_e4.hex_b9.Def_rsg_quartic_runtime_07

set_option autoImplicit false

theorem RSGPaper.QuarticAssignmentRead.reads_assignment :
∀ {side : ℕ} (p : RSGPaper.QuarticSliceRead.Potential side),
  RSGPaper.QuarticDataTensor.HomogeneousBound p →
    RSGPaper.QuarticFixedRows.Constrained p →
      (∀ (S : Finset (Fin (RSGPaper.QuarticChannelLayout.dataWidth side))),
          p S ≠ 0 → Set.InjOn (RSGPaper.QuarticLiteralDirection.group side) ↑S) →
        ∀ (slot : RSGPaper.QuarticChannelLayout.Slot side) (negative : Bool),
          have x := RSGPaper.QuarticLiteralDirection.literal slot negative;
          RSGPaper.CubicGauge.scalar x (RSGPaper.CubicGauge.gradient p)
              (RSGPaper.QuarticClauseBit.excludeGroup (RSGPaper.QuarticLiteralDirection.group side) 0 x) =
            RSGPaper.QuarticAssignmentRead.assignment p slot + if negative = Bool.true then 1 else 0 := by sorry
