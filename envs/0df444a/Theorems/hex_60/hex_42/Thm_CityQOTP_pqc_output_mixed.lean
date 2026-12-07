-- Prove2me | Theorems.hex_60.hex_42.Thm_CityQOTP_pqc_output_mixed
-- name    : CityQOTP.pqc_output_mixed
-- status  : Proved
-- author  : @axhoover
-- created : 2026-12-07T22:33:44.692229+00:00
-- url     : https://prove2.me/theorems/6042972d-d403-55a5-ae2c-d7de01c44766
-- title:
--   The output of a private quantum channel is the maximally mixed state
-- statement:
--   A channel $P=(K,p,U)$ on a finite register $A$ consists of a finite key set $K$, weights $p_k$ and operators $U_k$ on $\mathbb{C}^A$; it is *valid* if $p$ is a probability distribution and every $U_k$ is unitary. It encrypts by $\mathcal{E}_P(M)=\sum_k p_kU_kMU_k^\dagger$ (and $\mathcal{E}^R_P$ acts as $U_k\otimes 1$ on $A\otimes R$), and is *perfectly private with output* $\rho_0$ if $\mathcal{E}_P(\rho)=\rho_0$ for every density matrix $\rho$ on $A$.
--
--   (AMTW00, Theorem 4.3, for the set of all states.) Let $P$ be a valid channel on a finite register $A$ that is perfectly private with output $\rho_0$. Then
--
--   $$\rho_0=\frac{1}{|A|}\cdot 1 .$$
-- source:
--   Ambainis–Mosca–Tapp–de Wolf, Private quantum channels, FOCS 2000, https://arxiv.org/abs/quant-ph/0003101, Theorem 4.3

import Mathlib
import Definitions.hex_fa.hex_16.Def_CityQOTP

namespace CityQOTP

open scoped BigOperators Matrix ComplexOrder

/-- **The ciphertext of a private quantum channel is maximally mixed** (AMTW00 Theorem 4.3
with `S` the set of all states). If a private quantum channel on `A` (probability distribution
over unitaries, no ancilla) encrypts every density matrix to `ρ₀`, then `ρ₀ = 1 / |A|`. -/
theorem pqc_output_mixed {A : Type} [Fintype A] [DecidableEq A] (P : PQC A)
    (hP : P.IsValid) (ρ₀ : Matrix A A ℂ) (hpriv : P.IsPrivate ρ₀) :
    ρ₀ = ((Fintype.card A : ℂ))⁻¹ • (1 : Matrix A A ℂ) := by
  sorry

end CityQOTP
