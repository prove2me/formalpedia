-- Prove2me | Theorems.hex_74.hex_b6.Thm_TransducerLCU_exactLCUWithPublicOffset
-- name    : TransducerLCU.exactLCUWithPublicOffset
-- status  : Proved
-- author  : @Yuxin
-- created : 2026-12-12T17:47:28.858745+00:00
-- url     : https://prove2.me/theorems/74b66f4d-9436-5e32-bd4d-cc664de9b824
-- title:
--   Exact coherent LCU with a public matrix term
-- statement:
--   Consider publicly specified shared-access circuits $U_j$ with lengths $C_j$, a fixed signal state, and their coherent slot-select oracle. Let $F$ be a public matrix with operator norm at most $1/2$, and let $v_j\ge0$ have sum at most $1/2$. There is an oracle circuit fixed from the public data that uses at most $\max_j C_j$ coherent-select calls. For every choice of unitary primitives its signal block exactly equals
--   $$F+\sum_j v_j\,\operatorname{block}(U_j).$$
--   The added public term covers known contributions that require no oracle calls. This statement supplies the exact circuit construction used in the small weighted-cost regime of the transducer LCU theorem.
-- source:
--   Standard state-preparation/select LCU in the shared-slot model of https://arxiv.org/abs/2609.40073v1, Assumption 2.1 and Sec. 4.2, pp. 10 and 29. The public matrix term is an auxiliary extension.

import Mathlib
import Definitions.hex_a8.hex_a4.Def_TransducerLCU_SharedAccess

open Matrix TransducerLCU
open scoped Matrix.Norms.L2Operator

theorem TransducerLCU.exactLCUWithPublicOffset
    (Sys Sig Ix : Type) [Fintype Sys] [DecidableEq Sys] [Fintype Sig] [DecidableEq Sig]
    [Fintype Ix] [DecidableEq Ix] (sig0 : Sig) (r : ℕ) (D : SharedCircuits (Sig × Sys) Ix r)
    (F : Matrix Sys Sys ℂ) (v : Ix → ℝ)
    (hF : ‖F‖ ≤ 1 / 2) (hv : ∀ j, 0 ≤ v j) (hSum : ∑ j, v j ≤ 1 / 2) :
    ∃ circ : OracleCircuit Unit (fun _ => D.SelIdx × (Sig × Sys)) Sys,
      (circ.queryCount : ℝ) ≤ D.Cmax ∧
      ∀ P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ,
        (∀ i, P i ∈ Matrix.unitaryGroup (Sig × Sys) ℂ) →
        circ.IsBlockEncodingAt (fun _ => D.selQ P) 1 0
          (F + ∑ j, (v j : ℂ) • blockOf (D.U P j) sig0) := by sorry
