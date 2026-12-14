-- Prove2me | Theorems.hex_8c.hex_64.Thm_GeneralQPA_corollary_S4_14
-- name    : GeneralQPA.corollary_S4_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:09.370575+00:00
-- url     : https://prove2.me/theorems/8c6469a9-c80f-52c1-9a0e-75cd187533c8
-- title:
--   Corollary S4.14 — normalized geometric limits of the extensive products
-- statement:
--   In the setting of Lemma S4.13, uniformly over the allowed $R$, $\delta$ and $t$,
--
--   $$P^+_n(t)=\Big(\frac{\delta}{\delta+R}\Big)^t+O^{(n)}_{c,\epsilon}(n^{-1}s^t),\qquad P^-_n(t)=\Big(\frac{\delta-R}{\delta}\Big)^t+O^{(n)}_{c,\epsilon}(n^{-1}s^t),$$
--
--   with the convention $0^0=1$, so that a vanishing base gives the Kronecker delta $\delta_t$.
--
--   Differences from the source:
--   - encoding: δ ≥ ϵ with nδ ∈ ℤ and m = nR ∈ ℤ_{>0} → a = nδ ∈ ℤ with a ≥ nϵ and m ∈ ℕ, m > 0 (δ = a/n, R = m/n); reason: a reparametrization of the same data
--   - encoding: O^{(n)} / o-terms with subscripts → explicit ∃ K, N (resp. ∀ η ∃ N) quantifiers placed before the uniformly quantified variables; reason: Section S1 A
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Corollary S4.14, p. 27 (PDF 43)

import Mathlib
import Definitions.hex_3b.hex_f3.Def_GeneralQPA_Rates

namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

/-- Corollary S4.14 (Normalized approximation for extensive products), PDF 43. In the setting of
Lemma S4.13 (`δ = a/n`, `R = m/n`), uniformly in `R`, `δ` and `t`:
`P^+_n(t) = (δ/(δ + R))^t + O^{(n)}_{c,ϵ}(n^{−1} s^t)` and `P^-_n(t) = ((δ − R)/δ)^t + O^{(n)}_{c,ϵ}(n^{−1} s^t)`
(Eq. (S155)), with `0^0 = 1`. -/
theorem corollary_S4_14 (s : ℝ) (hs : 1 < s) (ϵ : ℝ) (hϵ : 0 < ϵ) (c : ℤ) (hc : 0 < c) :
    ∃ K : ℝ, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ (a : ℤ) (m t : ℕ), 0 < m → (n : ℝ) * ϵ ≤ a →
      |extProdPlus a c m t - ((a : ℝ) / ((a : ℝ) + m)) ^ t| ≤ K * s ^ t / n ∧
        ((m : ℤ) ≤ a → |extProdMinus a c m t - (((a : ℝ) - m) / (a : ℝ)) ^ t| ≤ K * s ^ t / n) := by sorry

end GeneralQPA
