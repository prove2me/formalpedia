-- Prove2me | Theorems.hex_a1.hex_74.Thm_PiNormality_ClearedRows_scale_entry
-- name    : PiNormality.ClearedRows.scale_entry
-- status  : Proved
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T09:53:50.275545+00:00
-- url     : https://prove2.me/theorems/a174404d-a64d-57d9-bff6-7133ac3a0dd1
-- title:
--   Effect of coordinate rescaling on an interpolation entry
-- statement:
--   Multiplying each center coordinate and each auxiliary polynomial by a nonzero scalar $q_i$ multiplies the entry indexed by $\alpha,\beta$ by $\prod_i q_i^{\alpha_i}/\prod_i q_i^{\beta_i}$.
-- source:
--   https://github.com/YinkaiYu/pi-base-b-irrationality-exponent/blob/0b60ba12b97a56bacf0670334dbaf0f7af7ec5af/lean/ResearchClearedRows.lean#L11-L38

import Mathlib
import Definitions.hex_52.hex_12.Def_OAIQ068A009
import Definitions.hex_0e.hex_bd.Def_OAIQ068A017
import Definitions.hex_3b.hex_29.Def_PiBaseB_ClearedMinor
import Definitions.hex_f3.hex_eb.Def_PiBaseB_TaylorDenominator
open scoped BigOperators Topology
open Filter Topology Asymptotics OAI OAI.PiExponent
open OAI.PiExponent.InterpolationMatrix OAI.PiExponent.MatrixArithmetic
open PiNormality.ClearedRows
open PiNormality.ClearedRows

theorem PiNormality.ClearedRows.scale_entry {m : ℕ} (q r : Fin m → ℂ)
    (G : Fin m → Polynomial ℂ) (hq : ∀ i, q i ≠ 0)
    (j s h : ℕ) (β α : Fin m → ℕ) :
    ((∏ i, q i ^ α i) / (∏ i, q i ^ β i)) * entry r G j s β h α =
      entry (fun i => q i * r i) (fun i => Polynomial.C (q i) * G i) j s β h α := by sorry
