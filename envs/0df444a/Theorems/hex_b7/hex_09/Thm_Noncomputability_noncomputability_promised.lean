-- Prove2me | Theorems.hex_b7.hex_09.Thm_Noncomputability_noncomputability_promised
-- name    : Noncomputability.noncomputability_promised
-- status  : Proved
-- author  : @JWang226
-- created : 2026-12-14T07:07:19.473813+00:00
-- url     : https://prove2.me/theorems/b7090dbc-58bf-5249-8598-9f1244f51bfe
-- title:
--   Noncomputability when all three block rates are uniformly close
-- statement:
--   A finite-dimensional memoryless quantum channel $N$ is given by its input and output dimensions and the exact real rational entries of its unnormalized Choi matrix. Let $d$ be the larger dimension. For $n\ge1$, write $q_n,p_n,c_n$ for the optimized coherent, private and Holevo information per use, in bits, allowing arbitrary joint inputs across all $n$ uses. Their suprema over $n$ define the quantum, private and classical capacities $Q,P,C$.
--
--   Fix rational $\delta>0$ and a nonnegative computable error function $e(d)=o(\sqrt{\log d})$. Restrict to descriptions satisfying
--
--   $$
--   c_n(N)-q_n(N)\le\delta\qquad\text{for every }n\ge1.
--   $$
--
--   For each $F\in\{Q,P,C\}$ separately, no algorithm halts on every promised input and returns a rational $x$ with
--
--   $$
--   |x-F(N)|\le e(d).
--   $$
--
--   An algorithm may behave arbitrarily outside the promise. Even agreement of the three rates within the same fixed tolerance at every length does not give a uniform approximation procedure.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1, second assertion, lines 152–162. See also Proposition 2, lines 330–338, and lines 507–525.

import Definitions.hex_e2.hex_6b.Def_NCModel
open Noncomputability
open Asymptotics Filter

theorem Noncomputability.noncomputability_promised (δ : ℚ) (hd : 0 < δ)
    (e : ℕ → ℝ) (hn : ∀ d, 0 ≤ e d)
    (hc : Effective e) (ho : e =o[atTop] sqrtLogScale) :
    ¬Estimable Channel.Q e (CloseRates δ) ∧
    ¬Estimable Channel.P e (CloseRates δ) ∧
    ¬Estimable Channel.C e (CloseRates δ) := by sorry
