-- Prove2me | Theorems.hex_ae.hex_01.Thm_MazurTransfer_order49_doubling_original_eval_27
-- name    : MazurTransfer.order49_doubling_original_eval_27
-- status  : Proved
-- author  : @Vas
-- created : 2026-10-07T03:14:47.745315+00:00
-- url     : https://prove2.me/theorems/ae013c77-2898-490d-a49e-7d3d70596feb
-- title:
--   Order-seven doubling: original evaluation at 27
-- statement:
--   For every rational parameter d, the exact original doubling polynomial evaluation certificate holds at the rational abscissa 27. This is one unchanged individual evaluation lemma from the original interpolation block.
-- source:
--   User MazurTheorem WIP54d43d8dda8a6fcf069cc02a815f850d762c5c0c. Exact original _private.MazurTorsion.Kubert.OrderSevenIsogenyDoublingCertificateEval6.0.MazurTorsion.Kubert.OrderSevenDoublingCertificate.Internal.eval_27; original Lean AST signature and every hypothesis preserved. Apache-2.0. Named downstream consumer: original MazurTorsion.Kubert.OrderSevenDoublingCertificate.Internal.evalBlock6, then the exact polynomial aggregate and full every-curve order49 exclusion.

import Definitions.hex_53.hex_7c.Def_MazurTransfer_Order49DirectEvaluationPredicates
open Polynomial

theorem MazurTransfer.order49_doubling_original_eval_27 (d : ℚ) : MazurTorsion.Kubert.OrderSevenDoublingCertificate.Internal.EvalCertificate d 27 := by sorry
