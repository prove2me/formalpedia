-- Prove2me | Theorems.hex_7d.hex_d3.Thm_LovaszTriangleFree_cert_primal_support_and_trace_ratios_gt_three
-- name    : LovaszTriangleFree.cert_primal_support_and_trace_ratios_gt_three
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:41:15.157963+00:00
-- url     : https://prove2.me/theorems/7dd33f25-0f0b-5683-9077-3007c428d623
-- title:
--   Cert primal support and trace ratios gt three: T20: Kernel-`decide` certificate of support compliance, symmetry, and strict > 3 trace ratio
-- statement:
--   T20: Kernel-`decide` certificate of support compliance, symmetry, and strict > 3 trace ratio
--       for both the G_40 integer circulant certificate (7570/2502 > 3) and the G_36 bilateral rational
--       bracket (3 < 3006271/1000577 < 75143/25000); exact 40x40 and 36x36 rational LDL^T positivity is
--       certified in scripts/verify_lovasz_tf.py (ZERO_FLOAT_AST_CLEAN).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `LovaszTriangleFree.cert_primal_support_and_trace_ratios_gt_three` from `src/lean/LovaszTriangleFree.lean` (`ARR-2026-4JBKA025H7830A0G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Lovasz theta(Gbar) Thresholds in Triangle-Free Graphs: Gauss-Dickson Quartic Rigidity, the Binary Weil-Kloosterman Family U(16^k), Exhaustive Circulant Mi", AIRR.SCIENCE record ARR-2026-4JBKA025H7830A0G, https://airr.science/papers/ARR-2026-4JBKA025H7830A0G/ — src/lean/LovaszTriangleFree.lean#L525-L533

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem LovaszTriangleFree.cert_primal_support_and_trace_ratios_gt_three :
    checkQ40SupportAndRatio = true ∧
    (3 * 1000577 < 3006271) ∧
    (3006271 * 25000 < 75143 * 1000577) := by sorry
