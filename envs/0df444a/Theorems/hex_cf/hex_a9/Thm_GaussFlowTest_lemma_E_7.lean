-- Prove2me | Theorems.hex_cf.hex_a9.Thm_GaussFlowTest_lemma_E_7
-- name    : GaussFlowTest.lemma_E_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:32:29.403315+00:00
-- url     : https://prove2.me/theorems/cfa92d4c-4169-54f2-9bf9-6fa0c7c78872
-- title:
--   Lemma E.7 — closest-target normal form for fermions: $\psi\mapsto\sqrt{1-d^2}\,\Omega+d\eta$ with restricted excitations
-- statement:
--   For every $n$:
--   1. (Gaussian, parity $\sigma$) for every unit $\psi$ of parity $\sigma$ there are a Gaussian unitary $U$, for $\sigma$ odd a parity-changing unitary $W$ (a Majorana operator; $W=I$ for $\sigma$ even) and a phase $\theta$ with $e^{i\theta}WU\psi=\sqrt{1-d^2}\,\Omega+d\,\eta$ (E.32), $d=d_{G_F^\sigma}(\psi)$, where the vacuum $\Omega$ is a closest (even) Gaussian target of the transformed input and $\eta$ has only even particle numbers $2R\ge4$ (E.33); $\langle\Omega,\eta\rangle=0$, $\|\eta\|=1$ if $d>0$ and $\eta=0$ if $d=0$ (E.37).
--   2. (Slater, $k$ particles) for every unit $k$-particle $\psi$ a unitary change of orbitals and a phase give $\sqrt{1-d^2}\,e_1\wedge\cdots\wedge e_k+d\,\eta$ (E.34)-(E.35), $d$ the distance to the $k$-particle Slater determinants, the reference a closest target, and $\eta$ a $k$-particle vector with at least two orbitals outside $O=\operatorname{span}\{e_1,\dots,e_k\}$ (E.36), (E.37).
--   3. (No sector promise) every unit $\psi$ has a closest target in $G_F$ and in $S$; a Gaussian unitary, possibly a Majorana operator, and a phase give the same form with $d=d_{G_F}(\psi)$ and a deviation without $0$- and $2$-particle components; a unitary change of orbitals and a phase give the Slater form with $d=d_S(\psi)$, where the $k$-particle component of the deviation has at least two replacements and other particle numbers are allowed.
--
--   Differences from the source:
--   - encoding: a Gaussian unitary; a parity-changing unitary; orthonormal orbitals $e_j$ → a finite product of $\exp(\frac14\sum h_{pq}\gamma_p\gamma_q)$; the Majorana $\gamma_0$; after the orbital unitary the $e_j$ are the first $k$ modes; reason: same group (the convention of `GaussTesting.Gf`); any parity-changing Gaussian reflection works and $\gamma_0$ is one; orbitals are fixed by the orbital unitary
--   - encoding: $\eta_R\in\Lambda^{k-R}O\wedge\Lambda^RO^\perp$, $R\ge2$ → $\eta$ supported on $k$-particle configurations with at least two occupied modes beyond the first $k$ (`replacements`); reason: the occupation basis of the transformed orbitals spans these spaces
-- source:
--   arXiv:2609.40270v1, Lemma E.7, p. 49

import Definitions.hex_6f.hex_64.Def_GaussFlowTest_Fermion
import Definitions.hex_e3.hex_c6.Def_GaussFlowTest_Basic

namespace GaussFlowTest

open GaussTesting FermiCap.Gaussian Asymptotics
/-- **Lemma E.7** (expansion around a closest fermionic target), arXiv:2609.40270v1, p. 49.
(i) For a unit input of parity `σ`, a Gaussian unitary `U`, for odd parity a parity-changing unitary
`W` (a Majorana operator), and a global phase put it in the form `√(1 − d²) Ω + d η` (E.32), `d` its
distance to `G_F^σ`, with the vacuum `Ω` a closest even target and `η` supported on even particle
numbers `2R ≥ 4` (E.33); `⟨Ω, η⟩ = 0`, `‖η‖ = 1` if `d > 0`, `η = 0` if `d = 0` (E.37).
(ii) For a unit `k`-particle input, a unitary change of orbitals and a phase give
`√(1 − d²) e₁∧⋯∧e_k + d η` (E.34)-(E.35), `d` the distance to the `k`-particle Slater determinants,
the reference a closest target and `η` with at least two orbital replacements (E.36), (E.37).
(iii) Without a sector promise, closest targets in `G_F` and in `S` exist and the same reductions
apply; the Gaussian deviation has no 0- and 2-particle components, and the `k`-particle component of
the Slater deviation has at least two replacements. -/
theorem lemma_E_7 (n : ℕ) :
    (∀ σ : Fin 2, ∀ ψ : Ell2 (Qubits n), ‖ψ‖ = 1 → ψ ∈ paritySector n σ →
      ∃ U W : Op n, IsGaussUnitary n U ∧ (σ = 0 → W = 1) ∧
        (σ = 1 → ∃ h : 0 < 2 * n, W = majorana n ⟨0, h⟩) ∧
        ∃ θ : ℝ, ∃ η : Ell2 (Qubits n),
          (∀ x, fvec (Complex.exp (θ * Complex.I) • (W * U).mulVec (fun y => ψ y)) x =
            (Real.sqrt (1 - distTo ψ (GFsig n σ) ^ 2) : ℂ) * fvac n x +
              (distTo ψ (GFsig n σ) : ℂ) * η x) ∧
          (∀ x, (occNum x % 2 = 1 ∨ occNum x < 4) → η x = 0) ∧
          inner ℂ (fvac n) η = 0 ∧ (0 < distTo ψ (GFsig n σ) → ‖η‖ = 1) ∧
          (distTo ψ (GFsig n σ) = 0 → η = 0) ∧
          ∀ g ∈ GFsig n 0,
            ‖inner ℂ g (fvec (Complex.exp (θ * Complex.I) • (W * U).mulVec (fun y => ψ y)))‖ ≤
              ‖inner ℂ (fvac n) (fvec (Complex.exp (θ * Complex.I) • (W * U).mulVec (fun y => ψ y)))‖) ∧
    (∀ k : ℕ, ∀ ψ : Ell2 (Qubits n), ‖ψ‖ = 1 → ψ ∈ numberSector n k →
      ∃ V : Op n, IsOrbitalUnitary n V ∧ ∃ θ : ℝ, ∃ η : Ell2 (Qubits n),
        (∀ x, fvec (Complex.exp (θ * Complex.I) • V.mulVec (fun y => ψ y)) x =
          (Real.sqrt (1 - distTo ψ (slaterK n k) ^ 2) : ℂ) * basisVec n (occRange n 0 k) x +
            (distTo ψ (slaterK n k) : ℂ) * η x) ∧
        (∀ x, (occNum x ≠ k ∨ replacements k x < 2) → η x = 0) ∧
        inner ℂ (fvec (basisVec n (occRange n 0 k))) η = 0 ∧
        (0 < distTo ψ (slaterK n k) → ‖η‖ = 1) ∧ (distTo ψ (slaterK n k) = 0 → η = 0) ∧
        ∀ g ∈ slaterK n k,
          ‖inner ℂ g (fvec (Complex.exp (θ * Complex.I) • V.mulVec (fun y => ψ y)))‖ ≤
            ‖inner ℂ (fvec (basisVec n (occRange n 0 k)))
              (fvec (Complex.exp (θ * Complex.I) • V.mulVec (fun y => ψ y)))‖) ∧
    (∀ ψ : Ell2 (Qubits n), ‖ψ‖ = 1 →
      (∃ g ∈ Gf n, ∀ g' ∈ Gf n, ‖inner ℂ g' ψ‖ ≤ ‖inner ℂ g ψ‖) ∧
      (∃ g ∈ slaterSet n, ∀ g' ∈ slaterSet n, ‖inner ℂ g' ψ‖ ≤ ‖inner ℂ g ψ‖) ∧
      (∃ U W : Op n, IsGaussUnitary n U ∧ (W = 1 ∨ ∃ h : 0 < 2 * n, W = majorana n ⟨0, h⟩) ∧
        ∃ θ : ℝ, ∃ η : Ell2 (Qubits n),
          (∀ x, fvec (Complex.exp (θ * Complex.I) • (W * U).mulVec (fun y => ψ y)) x =
            (Real.sqrt (1 - distTo ψ (Gf n) ^ 2) : ℂ) * fvac n x + (distTo ψ (Gf n) : ℂ) * η x) ∧
          (∀ x, (occNum x = 0 ∨ occNum x = 2) → η x = 0) ∧
          inner ℂ (fvac n) η = 0 ∧ (0 < distTo ψ (Gf n) → ‖η‖ = 1) ∧ (distTo ψ (Gf n) = 0 → η = 0) ∧
          ∀ g ∈ Gf n,
            ‖inner ℂ g (fvec (Complex.exp (θ * Complex.I) • (W * U).mulVec (fun y => ψ y)))‖ ≤
              ‖inner ℂ (fvac n) (fvec (Complex.exp (θ * Complex.I) • (W * U).mulVec (fun y => ψ y)))‖) ∧
      (∃ k : ℕ, ∃ V : Op n, IsOrbitalUnitary n V ∧ ∃ θ : ℝ, ∃ η : Ell2 (Qubits n),
        (∀ x, fvec (Complex.exp (θ * Complex.I) • V.mulVec (fun y => ψ y)) x =
          (Real.sqrt (1 - distTo ψ (slaterSet n) ^ 2) : ℂ) * basisVec n (occRange n 0 k) x +
            (distTo ψ (slaterSet n) : ℂ) * η x) ∧
        (∀ x, occNum x = k → replacements k x < 2 → η x = 0) ∧
        inner ℂ (fvec (basisVec n (occRange n 0 k))) η = 0 ∧
        (0 < distTo ψ (slaterSet n) → ‖η‖ = 1) ∧ (distTo ψ (slaterSet n) = 0 → η = 0) ∧
        ∀ g ∈ slaterSet n,
          ‖inner ℂ g (fvec (Complex.exp (θ * Complex.I) • V.mulVec (fun y => ψ y)))‖ ≤
            ‖inner ℂ (fvec (basisVec n (occRange n 0 k)))
              (fvec (Complex.exp (θ * Complex.I) • V.mulVec (fun y => ψ y)))‖)) := by sorry

end GaussFlowTest
