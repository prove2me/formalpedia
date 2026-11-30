-- Prove2me | Theorems.hex_d8.hex_72.Thm_RamanujanLiftTower136_Tower_field_and_split_primes
-- name    : RamanujanLiftTower136.Tower.field_and_split_primes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:44:14.921844+00:00
-- url     : https://prove2.me/theorems/d87277e1-840e-5a26-b861-39362742da17
-- title:
--   $X^2-X-4$ splits mod $p\equiv1\ (17)$; $\omega^2-\omega-4=0$, $\eta\rho=2$
-- statement:
--   This records the elementary facts of Sections 3.1–3.2 about the field $F=\mathbb Q(\sqrt{17})$ and the primes used for levels and adjacency.
--
--   1. **Splitting of admissible primes.** For every prime $p\equiv1\pmod{17}$, the polynomial $X^2-X-4$ has two distinct roots in $\mathbb F_p$. By quadratic reciprocity ($17\equiv1\pmod 4$), $17$ is a nonzero square modulo $p$, and the roots are $(1\pm\sqrt{17})/2$. The smaller root $s_p$ defines the prime $P=(p,\omega-s_p)$ of norm $p$ in (3.3).
--
--   2. **The field identities (3.1)–(3.2).** With $r=\sqrt{17}$, $\omega=(1+r)/2$, $\eta=(5+r)/2$ and $\rho=(5-r)/2$:
--   $$\omega^2-\omega-4=0,\qquad \eta=\omega+2,\qquad \rho=3-\omega,\qquad \eta\rho=2 .$$
--   In particular $N_{F/\mathbb Q}(\eta)=\eta\rho=2$, since $\rho$ is the Galois conjugate of $\eta$; this gives $(2)=QQ'$ with $Q=(\eta)$ and $Q'=(\rho)$.
--
--   **Formalization Note** Part 2 is stated in the real embedding $\tau_+$ ($r=\sqrt{17}>0$).
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 3.1 equation (3.1) and Section 3.2: 'The identities ηρ = 2 and N(η) = N(ρ) = 2 give ... (3.2)' and 'Quadratic reciprocity implies that 17 is a nonzero square modulo p, so X^2 − X − 4 has two distinct roots in F_p' (before (3.3))

import Mathlib

theorem RamanujanLiftTower136.Tower.field_and_split_primes :
    (∀ p : ℕ, p.Prime → p ≡ 1 [MOD 17] →
      ∃ s t : ZMod p, s ≠ t ∧ s ^ 2 - s - 4 = 0 ∧ t ^ 2 - t - 4 = 0) ∧
    (let r := Real.sqrt 17
     let ω := (1 + r) / 2
     let η := (5 + r) / 2
     let ρ := (5 - r) / 2
     ω ^ 2 - ω - 4 = 0 ∧ η = ω + 2 ∧ ρ = 3 - ω ∧ η * ρ = 2) := by sorry
