-- Prove2me | Theorems.hex_7e.hex_b0.Thm_OnlineRealSampling_Exact_Aux_machine_run_local
-- name    : OnlineRealSampling.Exact.Aux.machine_run_local
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:16:57.177421+00:00
-- url     : https://prove2.me/theorems/7eb03fe6-0e8c-5999-b15d-867a31b9ded5
-- title:
--   Locality of machine runs
-- statement:
--   Let $A$ be a step machine run with oracle access $O$ and word size $w$ from the state $s$ on the fair-bit stream $\omega=(\omega_0,\omega_1,\dots)$. If the run halts with final configuration $c$, having read the $c.\mathrm{pos}$ bits $\omega_0,\dots,\omega_{c.\mathrm{pos}-1}$, then for every stream $\omega'$ agreeing with $\omega$ on these positions,
--
--   $$\mathrm{run}(A,O,w,\omega',s)=\mathrm{run}(A,O,w,\omega,s)=c.$$
--
--   A halted run therefore depends only on the bits it has read; this is the basic fact behind all stopping-time arguments for the samplers of the paper.
--
--   **Formalization Note** Machines, oracles, fair bits and Algorithm 2 are those of the mission's definition files (`Def_OnlineRealSampling_Exact_*`).
-- source:
--   Draper–Harris–Saad, Online Random Sampling with Real Probabilities, STOC 2027 submission #103, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/103.pdf, Section 5 (implicit in the analysis of Algorithm 3)

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online

open MeasureTheory
open scoped ENNReal

namespace OnlineRealSampling.Exact.Aux


/-- Locality of machine runs: a halted run depends only on the fair bits it has read. -/
theorem machine_run_local {σ : Type} (A : Machine σ) (O : OracleAccess) (w : ℕ)
    (ω ω' : ℕ → Bool) (s : σ) (c : Config σ) (h : A.run O w ω s = some c)
    (hω : ∀ j, j < c.pos → ω' j = ω j) :
    A.run O w ω' s = some c := by sorry
end OnlineRealSampling.Exact.Aux
