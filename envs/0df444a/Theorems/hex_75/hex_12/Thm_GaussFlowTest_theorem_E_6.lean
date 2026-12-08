-- Prove2me | Theorems.hex_75.hex_12.Thm_GaussFlowTest_theorem_E_6
-- name    : GaussFlowTest.theorem_E_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:48:18.56768+00:00
-- url     : https://prove2.me/theorems/7512319f-8d74-557b-bcfb-29797e89a72e
-- title:
--   Theorem E.6 — mode-independent bounds $\ell_{1/8}(d_{GF}^2)\le R_{GF,2}\le U_2(d_{GF}^2)$ and $\ell_{1/6}(d_S^2)\le R_{S,2}\le U_2(d_S^2)$, with and without sector promise
-- statement:
--   For every $n$ and every unit $\psi$ of the $n$-mode fermionic Fock space, without a sector promise: $\ell_{1/8}(d_{G_F}(\psi)^2)\le R_{GF,2}(\psi)\le U_2(d_{G_F}(\psi)^2)$ (E.30) and $\ell_{1/6}(d_S(\psi)^2)\le R_{S,2}(\psi)\le U_2(d_S(\psi)^2)$ (E.31). If $\psi$ has parity $\sigma$, the Gaussian bounds hold with the distance to $G_F^\sigma$; if $\psi$ has particle number $k$, the Slater bounds hold with the distance to the $k$-particle Slater determinants.
--
--   Differences from the source:
--   - encoding: $G_F$, $P_{GF,2}$ → published `GaussTesting.Gf`, `GaussTesting.testGf`; reason: same objects
-- source:
--   arXiv:2609.40270v1, Theorem E.6, p. 49

import Definitions.hex_6f.hex_64.Def_GaussFlowTest_Fermion
import Definitions.hex_e3.hex_c6.Def_GaussFlowTest_Basic

namespace GaussFlowTest

open GaussTesting FermiCap.Gaussian Asymptotics
/-- **Theorem E.6** (fermionic distance bounds), arXiv:2609.40270v1, p. 49.
Every unit fermionic input, without a sector promise, satisfies
`ℓ_{1/8}(d_{GF}²) ≤ R_{GF,2}(ψ) ≤ U₂(d_{GF}²)` (E.30) and `ℓ_{1/6}(d_S²) ≤ R_{S,2}(ψ) ≤ U₂(d_S²)` (E.31).
The Gaussian bounds also hold for inputs of fixed parity `σ` with the distance to `G_F^σ`, and the
Slater bounds for inputs of fixed particle number `k` with the distance to the `k`-particle Slater
determinants. -/
theorem theorem_E_6 (n : ℕ) (ψ : Ell2 (Qubits n)) (hψ : ‖ψ‖ = 1) :
    (ellK (1 / 8) (distTo ψ (Gf n) ^ 2) ≤ rejProb (testGf n) ψ ∧
      rejProb (testGf n) ψ ≤ Uq 2 (distTo ψ (Gf n) ^ 2)) ∧
    (ellK (1 / 6) (distTo ψ (slaterSet n) ^ 2) ≤ rejProb (testS2 n) ψ ∧
      rejProb (testS2 n) ψ ≤ Uq 2 (distTo ψ (slaterSet n) ^ 2)) ∧
    (∀ σ : Fin 2, ψ ∈ paritySector n σ →
      ellK (1 / 8) (distTo ψ (GFsig n σ) ^ 2) ≤ rejProb (testGf n) ψ ∧
        rejProb (testGf n) ψ ≤ Uq 2 (distTo ψ (GFsig n σ) ^ 2)) ∧
    (∀ k : ℕ, ψ ∈ numberSector n k →
      ellK (1 / 6) (distTo ψ (slaterK n k) ^ 2) ≤ rejProb (testS2 n) ψ ∧
        rejProb (testS2 n) ψ ≤ Uq 2 (distTo ψ (slaterK n k) ^ 2)) := by sorry

end GaussFlowTest
