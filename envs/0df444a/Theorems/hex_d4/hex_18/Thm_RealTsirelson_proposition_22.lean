-- Prove2me | Theorems.hex_d4.hex_18.Thm_RealTsirelson_proposition_22
-- name    : RealTsirelson.proposition_22
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:32.716927+00:00
-- url     : https://prove2.me/theorems/d4189ee0-380b-57f0-85f1-38eb95979107
-- title:
--   Proposition 22 — parity-superselected FIT maps isometrically onto its realification, preserving probabilities and graded locality (corrected: channel clause)
-- statement:
--   **Proposition 22 (operational equivalence of fermionic information theory and its realification).** For $m$ and $\ell$ modes:
--
--   1. $\rho\mapsto\tfrac12\Gamma(\rho)$ is a bijection from the parity-invariant FIT states (160a) onto the realified states (189a);
--   2. $E\mapsto\Gamma(E)$ is a bijection from the parity-invariant FIT effects (160b) onto the realified effects (189b);
--   3. (channels, corrected) every parity-equivariant FIT channel (160c) has a realification $\tilde\Phi$ in (189c), $\tilde\Phi\circ\Gamma=\Gamma\circ\Phi$; and every $J$-linear $\tilde\Phi$ in (189c) realifies exactly one channel of (160c);
--   4. probabilities are preserved: $\operatorname{Tr}[\rho E]=\operatorname{Tr}[\tfrac12\Gamma(\rho)\Gamma(E)]$ and $\operatorname{Tr}[E\,\Phi(\rho)]=\operatorname{Tr}[\Gamma(E)\,\tilde\Phi(\tfrac12\Gamma(\rho))]$ whenever $\tilde\Phi$ realifies $\Phi$;
--   5. locality is preserved: for disjoint regions $I,K$ of modes and homogeneous $X\in A(I)_p$, $Y\in A(K)_q$ of the regional CAR algebras, $\Gamma(X)\Gamma(Y)=(-1)^{pq}\,\Gamma(Y)\Gamma(X)$.
--
--   Differences from the source:
--   - correction: the sets (160) are mapped isometrically onto the sets (189) by $(\tfrac12\Gamma,\Gamma,\mathrm{Ad}_\Gamma)$, including channels → (c1) every channel of (160c) has a realification in (189c); (c2) every $J$-linear channel of (189c) realifies exactly one channel of (160c); reason: as printed the channel correspondence is false: $\mathcal J$ in (189c) is the conjugation channel (page image p. 41), and $\mathrm{Ad}_\Gamma(\Phi)=\Gamma\circ\Phi\circ\Gamma^{-1}$ is defined only on $\Gamma(M_{d_A}(\mathbb C))$. Counterexample: $d_A=d_B=1$, $G$ trivial; the only CPTP map on $M_1(\mathbb C)$ is the identity, but $X\mapsto ZXZ$, $Z=\operatorname{diag}(1,-1)$, is real CPTP and satisfies $J(ZJ^TXJZ)J^T=ZXZ$ ($ZJ=-JZ$), so it lies in $C^{G,J}_{\mathbb R}(1\to1)$; on $\Gamma(c)$ it gives $\Gamma(\bar c)$ (complex conjugation, not a complex-linear map), and the twirl $X\mapsto\frac12(X+JXJ^T)$ is a third member that agrees with the identity on $\Gamma(M_1(\mathbb C))$. The corrected clause is what the proof's construction and the $J$-linearity used after Eq. (181) (p. 40) support; it excludes only the $J$-antilinear members of $C^{G,J}_{\mathbb R}$; for FIT take $m=\ell=0$ (one-dimensional Fock space, $P_0=1$), where the same map lies in (189c)
--   - correction: $\Theta_n\circ\Phi=\Phi\circ\Theta_m$ in (160c) and the bound $1_{d_m}$ in (182b), (189b) → $\Theta_\ell\circ\Phi=\Phi\circ\Theta_m$ and $1_{2d_m}$; reason: typos: $\Phi$ maps $B(F_m)$ to $B(F_\ell)$, and the real effects act on $\mathbb R^{2d_m}$ (Eq. (166))
--   - reading: "isometrically mapped" and "preserves all probabilities and locality assignments" → preservation of the Born pairings (4) and graded commutation of homogeneous elements of disjoint regional CAR algebras under $\Gamma$ (5); reason: the proof (p. 42): locality here is the graded commutation of subalgebras, carried by the $*$-homomorphism $\Gamma$; isometry means preservation of Born pairings, as in Theorem 17
--   - encoding: Fock space, $a_j$, $P_m=(-1)^N$ → occupation basis `Fin m → Fin 2`, Jordan–Wigner $a_j$ (Eq. (225)), $P_m$ as the diagonal matrix $(-1)^{\sum_kn_k}$; reason: the source's own representation; $N$ is diagonal with entries $\sum_kn_k$ in this basis
-- source:
--   arXiv:2610.06767v1, Proposition 22, p. 42

import Mathlib
import Definitions.hex_12.hex_b8.Def_RealQT_stdMap
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity
import Definitions.hex_00.hex_e4.Def_RealTsirelson_InvariantQT
import Definitions.hex_13.hex_b8.Def_RealTsirelson_Fermion

open scoped Kronecker Matrix ComplexOrder

namespace RealTsirelson

/-- **Proposition 22** (operational equivalence of fermionic information theory and its
realification, arXiv:2610.06767v1, p. 42; channel clause corrected). For `m, ℓ` modes:
(a) `ρ ↦ ½Γ(ρ)` is a bijection from the parity-invariant FIT states (160a) onto (189a);
(b) `E ↦ Γ(E)` is a bijection from the parity-invariant FIT effects (160b) onto (189b);
(c1) every parity-equivariant FIT channel (160c) is realified by a channel in (189c),
`Φ̃ ∘ Γ = Γ ∘ Φ`; (c2) every `J`-linear channel in (189c) realifies exactly one channel in (160c);
(d) probabilities are preserved: `Re Tr[ρ E] = Tr[½Γ(ρ) Γ(E)]` and
`Re Tr[E Φ(ρ)] = Tr[Γ(E) Φ̃(½Γ(ρ))]` whenever `Φ̃` realifies `Φ`;
(e) locality is preserved: for disjoint regions `I, K` and homogeneous `X ∈ A(I)_p`,
`Y ∈ A(K)_q`, `Γ(X) Γ(Y) = (−1)^{pq} Γ(Y) Γ(X)`. -/
theorem proposition_22 (m ℓ : ℕ) :
    Set.BijOn (fun ρ => (1 / 2 : ℝ) • RealQT.stdMap ρ) (StFIT m) (SFITR m) ∧
      Set.BijOn RealQT.stdMap (EffFIT m) (EFITR m) ∧
      (∀ Φ ∈ ChanFIT m ℓ, ∃ Φt ∈ CFITR m ℓ, Realifies Φt Φ) ∧
      (∀ Φt ∈ CFITR m ℓ, IsJLinear Φt →
        ∃! Φ : Matrix (Fock m) (Fock m) ℂ → Matrix (Fock ℓ) (Fock ℓ) ℂ,
          Φ ∈ ChanFIT m ℓ ∧ Realifies Φt Φ) ∧
      (∀ ρ ∈ StFIT m, ∀ E ∈ EffFIT m,
        (ρ * E).trace.re = ((1 / 2 : ℝ) • RealQT.stdMap ρ * RealQT.stdMap E).trace) ∧
      (∀ ρ ∈ StFIT m, ∀ E ∈ EffFIT ℓ, ∀ Φ ∈ ChanFIT m ℓ, ∀ Φt ∈ CFITR m ℓ,
        Realifies Φt Φ →
          (E * Φ ρ).trace.re = (RealQT.stdMap E * Φt ((1 / 2 : ℝ) • RealQT.stdMap ρ)).trace) ∧
      ∀ (I K : Finset (Fin m)), Disjoint I K → ∀ (p q : Fin 2)
        (X Y : Matrix (Fock m) (Fock m) ℂ), X ∈ homog m I p → Y ∈ homog m K q →
          RealQT.stdMap X * RealQT.stdMap Y =
            (-1 : ℝ) ^ (p.val * q.val) • (RealQT.stdMap Y * RealQT.stdMap X) := by sorry

end RealTsirelson
