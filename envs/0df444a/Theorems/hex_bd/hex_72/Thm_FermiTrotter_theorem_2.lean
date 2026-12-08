-- Prove2me | Theorems.hex_bd.hex_72.Thm_FermiTrotter_theorem_2
-- name    : FermiTrotter.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:47:44.561472+00:00
-- url     : https://prove2.me/theorems/bd72b0af-9edd-54c0-b50a-c48bbee6e540
-- title:
--   Theorem 2 — tightness: lower bounds (5) and (6) on nested-commutator seminorms
-- statement:
--   For every $p\ge1$ there is a constant $c>0$, depending only on $p$, such that:
--
--   (5) for all $n$, every positive integer $\eta\le n/2$ and all $s,w>0$ there is an interacting-electronic Hamiltonian $H=T+V$ (1) on $n$ spin orbitals ($\tau$ Hermitian, $V$ Hermitian) with $\|\tau\|=s$, $\|\nu\|_{\max}=w$,
--   $$\|[T,\dots[T,V]]\|_\eta\ge c\,s^pw\eta,\qquad\|[V,\dots[V,T]]\|_\eta\ge c\,(w\eta)^ps/n$$
--   ($p$ copies of $T$, resp. $V$);
--
--   (6) for all positive integers $d\le\eta\le n/2$ and all $u,w>0$ there is a $d$-sparse such Hamiltonian with $\|\tau\|_{\max}=u$, $\|\nu\|_{\max}=w$,
--   $$\|[T,\dots[T,V]]\|_\eta\ge c\,(ud)^pwd,\qquad\|[V,\dots[V,T]]\|_\eta\ge c\,(wd)^pu.$$
--
--   Differences from the source:
--   - reading: Ω(·) in (5) and (6) → one ∃ c > 0, depending only on p, quantified before n, η, d, s, u, w (no threshold on η, n); reason: Ω(·) hides a constant depending only on p; the theorem quantifies over every positive integer η ≤ n/2
--   - reading: "interacting-electronic Hamiltonian" (1), Hermiticity never stated → τ Hermitian and V = Σ ν_{lm}N_lN_m Hermitian (not ν Hermitian); reason: a Hamiltonian is Hermitian; T Hermitian ⇔ τ Hermitian, while V Hermitian is weaker than ν Hermitian, so the weaker condition is assumed
--   - encoding: "positive integer η ≤ n/2", "positive integer d ≤ η ≤ n/2" → 1 ≤ η ∧ 2η ≤ n, resp. 1 ≤ d ∧ d ≤ η ∧ 2η ≤ n; reason: the same integers
--   - encoding: max over the η-electron manifold (Eq. (33)) → real supremum ⨆ over the unit vectors of the η-electron subspace; reason: bounded and attained on the compact unit sphere when 0 ≤ η ≤ n, so it is the same maximum
-- source:
--   Su, Huang, Campbell, Nearly tight Trotterization of interacting electrons, arXiv:2012.09194v2, Theorem 2 (p. 6)

import Mathlib
import Definitions.hex_91.hex_87.Def_FermiTrotter_Basic

open scoped Matrix ComplexOrder

namespace FermiTrotter

/-- **Theorem 2** (tightness, p. 6). For every `p ≥ 1` there is a constant `c > 0` (depending
only on `p`) such that:
(5) for all `n`, every positive integer `η ≤ n/2` and all `s, w > 0` there is an
interacting-electronic Hamiltonian `H = T + V` (1) on `n` spin orbitals (`τ` Hermitian, `V`
Hermitian) with `‖τ‖ = s`, `‖ν‖_max = w`, `‖[T, … [T, V]]‖_η ≥ c s^p w η` and
`‖[V, … [V, T]]‖_η ≥ c (wη)^p s/n` (`p` copies of `T`, resp. `V`);
(6) for all positive integers `d ≤ η ≤ n/2` and all `u, w > 0` there is a `d`-sparse such
Hamiltonian with `‖τ‖_max = u`, `‖ν‖_max = w`, `‖[T, … [T, V]]‖_η ≥ c (ud)^p wd` and
`‖[V, … [V, T]]‖_η ≥ c (wd)^p u`. -/
theorem theorem_2 (p : ℕ) (hp : 1 ≤ p) :
    ∃ c : ℝ, 0 < c ∧
      (∀ (n η : ℕ) (s w : ℝ), 1 ≤ η → 2 * η ≤ n → 0 < s → 0 < w →
        ∃ τ ν : Matrix (Fin n) (Fin n) ℂ,
          τ.IsHermitian ∧ (interaction ν).IsHermitian ∧ opNorm τ = s ∧ maxNorm ν = w ∧
          c * s ^ p * w * η ≤ seminorm η (adIter (kinetic τ) p (interaction ν)) ∧
          c * (w * η) ^ p * s / n ≤ seminorm η (adIter (interaction ν) p (kinetic τ))) ∧
      (∀ (n d η : ℕ) (u w : ℝ), 1 ≤ d → d ≤ η → 2 * η ≤ n → 0 < u → 0 < w →
        ∃ τ ν : Matrix (Fin n) (Fin n) ℂ,
          τ.IsHermitian ∧ (interaction ν).IsHermitian ∧ IsSparse d τ ν ∧
          maxNorm τ = u ∧ maxNorm ν = w ∧
          c * (u * d) ^ p * w * d ≤ seminorm η (adIter (kinetic τ) p (interaction ν)) ∧
          c * (w * d) ^ p * u ≤ seminorm η (adIter (interaction ν) p (kinetic τ))) := by sorry

end FermiTrotter
