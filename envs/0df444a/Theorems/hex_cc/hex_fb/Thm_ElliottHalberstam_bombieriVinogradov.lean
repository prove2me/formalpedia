-- Prove2me | Theorems.hex_cc.hex_fb.Thm_ElliottHalberstam_bombieriVinogradov
-- name    : ElliottHalberstam.bombieriVinogradov
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:08:52.489467+00:00
-- url     : https://prove2.me/theorems/ccfb1676-1503-57d4-8596-6b7f417d0c43
-- title:
--   The Bombieri–Vinogradov theorem
-- statement:
--   For every $\theta < 1/2$ and every $A > 0$ there is a constant $C > 0$ such that for all integers $x > 2$,
--   $$\sum_{1 \le q \le x^\theta} \max_{(a,q)=1} \Big| \pi(x; q, a) - \frac{\pi(x)}{\varphi(q)} \Big| \le \frac{C x}{(\log x)^A},$$
--   where $\pi(x; q, a)$ is the number of primes $p \le x$ with $p \equiv a \pmod q$ and $\pi(x)$ is the number of primes up to $x$. Equivalently, the Elliott–Halberstam bound $EH(\theta)$ holds for every $\theta < 1/2$.
--
--   _Role:_ the classical statement of the Bombieri–Vinogradov theorem (1965), proved without any hypothesis.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/SiegelTheorem.lean#L342-L343

import Mathlib
import Definitions.hex_7d.hex_d5.Def_EH_SiegelTheorem

open Finset Filter Topology
open ArithmeticFunction hiding log
open scoped ComplexOrder LSeries.notation
open DirichletCharacter
open ElliottHalberstam

theorem ElliottHalberstam.bombieriVinogradov : BombieriVinogradovStatement := by sorry
