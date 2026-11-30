-- Prove2me | Theorems.hex_77.hex_2f.Thm_OnlineRealSampling_Exact_Aux_online_local
-- name    : OnlineRealSampling.Exact.Aux.online_local
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:16:55.134933+00:00
-- url     : https://prove2.me/theorems/772fc129-5ffd-5bd3-badb-920e47fd1973
-- title:
--   Locality of Algorithm 2
-- statement:
--   Fix an adaptive rule assigning to each output history $[X_1,\dots,X_{i-1}]$ the oracle of the $i$-th request. If the first $n$ iterations of Algorithm 2 halt on the fair-bit stream $\omega$, consuming $T_n$ bits, then they produce the same state, outputs and records on every stream $\omega'$ that agrees with $\omega$ on the first $T_n$ positions.
--
--   **Formalization Note** Machines, oracles, fair bits and Algorithm 2 are those of the mission's definition files (`Def_OnlineRealSampling_Exact_*`).
-- source:
--   Draper–Harris–Saad, Online Random Sampling with Real Probabilities, STOC 2027 submission #103, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/103.pdf, Algorithm 2, p. 8

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online

open MeasureTheory
open scoped ENNReal

namespace OnlineRealSampling.Exact.Aux


/-- Locality of Algorithm 2: the first `n` iterations depend only on the fair bits they read. -/
theorem online_local (w : ℕ) (ε : ℝ) (orc : List ℕ → OracleAccess) (ω ω' : ℕ → Bool) (n : ℕ)
    (st : OnlineState) (h : onlineRun w ε orc ω n = some st)
    (hω : ∀ j, j < st.pos → ω' j = ω j) :
    onlineRun w ε orc ω' n = some st := by sorry
end OnlineRealSampling.Exact.Aux
