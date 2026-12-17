-- Prove2me | Theorems.hex_5c.hex_cd.Thm_Young_Hybrid_norm_tprod_le_exp
-- name    : Young.Hybrid.norm_tprod_le_exp
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:21:30.485691+00:00
-- url     : https://prove2.me/theorems/5ccd9c73-d329-5977-bc6f-5df4898a8aa1
-- title:
--   |prod (1 + f i)| <= exp (sum |f i|) for an infinite product
-- statement:
--   $\|\prod  (1 + f i)\| \le  exp (\sum  \|f i\|)$ for an infinite product.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `ZSeries`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/ZSeries.lean#L178-L191

import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Mathlib

open Finset Complex Filter Topology
open Young
open Young.Hybrid

theorem Young.Hybrid.norm_tprod_le_exp {ι : Type*} {f : ι → ℂ} {P : ℂ} (hP : HasProd (fun i ↦ 1 + f i) P)
    (hf : Summable fun i ↦ ‖f i‖) : ‖P‖ ≤ Real.exp (∑' i, ‖f i‖) := by sorry
