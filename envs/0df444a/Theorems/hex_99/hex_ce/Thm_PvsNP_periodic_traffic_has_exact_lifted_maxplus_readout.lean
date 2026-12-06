-- Prove2me | Theorems.hex_99.hex_ce.Thm_PvsNP_periodic_traffic_has_exact_lifted_maxplus_readout
-- name    : PvsNP.periodic_traffic_has_exact_lifted_maxplus_readout
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T22:13:43.594478+00:00
-- url     : https://prove2.me/theorems/99ce9a9b-8755-5daf-9226-72d48d0c0adf
-- title:
--   Exact finite-control walk readout for periodic capacity traffic
-- statement:
--   On the integer line let bond \(i\) have receiver capacity \(C_i\), periodic in space. Let its nonnegative transfer limit \(R_t(i)\) be periodic in time and space. Let a traffic evolution start from the first difference of a seed height, with \(0\le x_0(i)\le C_{i-1}\), and use transfers \(q_t(i)=\min(x_t(i),C_i-x_t(i+1),R_t(i))\). At every time \(T\), occupancies still satisfy their site bounds and are the first difference of a height \(H_T\). For each site \(i\), \(H_T(i)\) is the attained maximum of the seed height at the lifted finish plus the walk reward, over all length-\(T\) backward walks. The finite walk controller tracks time phase and spatial residue. From a state at site \(j\) and remaining time \(t+1\), it may move left for reward zero, stay for reward \(-R_t(j)\), or move right for reward \(-C_j\).
-- source:
--   Bond-dependent capacity and transfer-limit extension of the max-plus traffic height transform. Background: Nishinari and Takahashi, Analytical properties of ultradiscrete Burgers equation and rule-184 cellular automaton (1998), https://doi.org/10.1088/0305-4470/31/24/006.

import Mathlib

set_option autoImplicit false

theorem PvsNP.periodic_traffic_has_exact_lifted_maxplus_readout
    (p q : ℕ) [NeZero p] [NeZero q] (capacity : ZMod p → ℤ)
    (rate : ZMod q → ZMod p → ℤ) (seed : ℤ → ℤ) (traffic : ℕ → ℤ → ℤ)
    (initial : ∀ i, traffic 0 i = seed i - seed (i - 1))
    (initialBounds : ∀ i, 0 ≤ traffic 0 i ∧ traffic 0 i ≤ capacity ((i - 1 : ℤ) : ZMod p))
    (rateNonnegative : ∀ phase residue, 0 ≤ rate phase residue)
    (step : ∀ t i,
      let transfer := fun j : ℤ =>
        min (min (traffic t j) (capacity (j : ZMod p) - traffic t (j + 1)))
          (rate (t : ZMod q) (j : ZMod p))
      traffic (t + 1) i = traffic t i + transfer (i - 1) - transfer i)
    (time : ℕ) :
    let shift := fun branch : Fin 3 => if branch = 0 then (-1 : ℤ) else if branch = 1 then 0 else 1
    let advance := fun (state : (ZMod q × ZMod p) × ℤ × ℤ) (branch : Fin 3) =>
      let phase := state.1.1 - 1
      let residue := state.1.2
      let jump := shift branch
      let reward := if branch = 0 then 0 else if branch = 1 then -rate phase residue else -capacity residue
      ((phase, residue + (jump : ZMod p)), state.2.1 + jump, state.2.2 + reward)
    let score := fun (i : ℤ) (route : List (Fin 3)) =>
      let finish := route.foldl advance (((time : ZMod q), (i : ZMod p)), i, 0)
      seed finish.2.1 + finish.2.2
    ∃ height : ℤ → ℤ, ∀ i : ℤ,
      traffic time i = height i - height (i - 1) ∧
      (0 ≤ traffic time i ∧ traffic time i ≤ capacity ((i - 1 : ℤ) : ZMod p)) ∧
      (∀ route : List (Fin 3), route.length = time → score i route ≤ height i) ∧
      (∃ route : List (Fin 3), route.length = time ∧ score i route = height i) := by sorry
