-- Prove2me | Theorems.hex_d8.hex_18.Thm_SublinearPauli_Fidelity_lab_norm_counting
-- name    : SublinearPauli.Fidelity.lab_norm_counting
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:06:54.16838+00:00
-- url     : https://prove2.me/theorems/d81822d8-bfc6-5241-bb0b-a27a2a1c020b
-- title:
--   Counting identity for the lab-state norm
-- statement:
--   For any $2^N\times2^N$ complex matrix $\sigma$ and any real $\gamma$, the lab-state norm
--
--   $$W_\gamma(\sigma)=\sum_{(Q,Q')\in\mathcal S}\frac{|\hat\sigma(Q\Delta Q')|^{\frac2{1-\gamma}}}{3^{N-w(Q\cap Q')}}$$
--
--   satisfies
--
--   $$W_\gamma(\sigma)=\Big(\frac{10}3\Big)^N\sum_{Z\in\{I,X,Y,Z\}^N}\frac{|\hat\sigma(Z)|^{\frac2{1-\gamma}}}{5^{w(Z)}}.$$
--
--   For a fixed $Z$, compatible pairs with $Q\Delta Q'=Z$ split each non-identity letter of $Z$ between $Q$ and $Q'$ (two ways, intersection $I$), and at identity positions of $Z$ have $Q_i=Q'_i$ (weight $3$ for a common non-identity letter, $1$ for $I$); this gives the factor $\frac13\cdot2$ per non-identity and $\frac13\cdot10$ per identity position.
-- source:
--   Dharmavarapu, Acharya, Yu, Liu, Sublinear Copies Suffice for Fidelity Estimation with Pauli Measurements, STOC 2027 submission #230, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/230.pdf, proof of Lemma 4, eqs. (2)–(3), p.15

import Mathlib
import Definitions.hex_d6.hex_fd.Def_SublinearPauli_Fidelity_Protocol

open ClassicalShadow.Linear

namespace SublinearPauli.Fidelity

/-- Counting identity for the lab-state norm (proof of Lemma 4, eqs. (2)–(3), p.15):
`W_γ(σ) = (10/3)^N Σ_Z |σ̂(Z)|^{2/(1−γ)} / 5^{w(Z)}`. -/
theorem lab_norm_counting {N : ℕ} (σ : Op N) (γ : ℝ) :
    energyW γ σ = (10 / 3 : ℝ) ^ N *
      ∑ Z : PauliString N, |coeff σ Z| ^ (2 / (1 - γ)) / (5 : ℝ) ^ (weight Z) := by sorry

end SublinearPauli.Fidelity
