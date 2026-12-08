-- Prove2me | Theorems.hex_bd.hex_6b.Thm_FebitNonlocal_theorem_B_2
-- name    : FebitNonlocal.theorem_B_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:15:12.092616+00:00
-- url     : https://prove2.me/theorems/bd6baa10-2d89-5da2-9b3d-b7959d9b9d4f
-- title:
--   Theorem B.2 (corrected: local isometries, relations on the support) — full self-testing of a fixed loop of $N\ge3$ parties
-- statement:
--   Let $N\ge3$, fix the loop $1\to2\to\cdots\to N\to1$ (party $i+1$ receives the half of the state $|\psi_i\rangle$ prepared by party $i$) and phases with $\sum_{i=1}^N\varphi_i\equiv\phi_l\pmod{2\pi}$, $\phi_l\in\{0,\pi\}$ (B.16). The trusted strategy has sources $|\psi_i\rangle_{iL,(i+1)R}=(|01\rangle+e^{i\varphi_i}|10\rangle)/\sqrt2$ (B.15) and measurements (B.7) with the coefficients (B.17) for party $1$ and (B.18) for parties $2,\dots,N$.
--
--   Then every strategy with the same output distribution for this loop — states $|\hat\psi_i\rangle\in H_{iL}\otimes H_{(i+1)R}$ and projective measurements $\hat\Pi^a_{i,x}$ on $H_{iR}\otimes H_{iL}$, Hilbert spaces of arbitrary dimension — is the trusted strategy up to local isometries:
--
--   - there are junk Hilbert spaces $J_{iL}$, $J_{iR}$ and isometries $W_{iL}:H_{iL}\to S_{iL}\otimes J_{iL}$, $W_{iR}:H_{iR}\to S_{iR}\otimes J_{iR}$, $S\cong\mathbb C^2$;
--   - there are unit vectors $|\zeta_i\rangle\in J_{iL}\otimes J_{(i+1)R}$ and phases $\hat\varphi_i$ with $\sum_i\hat\varphi_i\equiv\phi_l\pmod{2\pi}$ such that $(W_{iL}\otimes W_{(i+1)R})|\hat\psi_i\rangle=\tfrac1{\sqrt2}(|01\rangle+e^{i\hat\varphi_i}|10\rangle)_{S_{iL}S_{(i+1)R}}\otimes|\zeta_i\rangle$ (B.19);
--   - with $W_i:=W_{iR}\otimes W_{iL}$, the conditional observables $\hat M^{(i)}_x=\hat\Pi^{1_+}_{i,x}-\hat\Pi^{1_-}_{i,x}$ (B.20) and $\mathcal X_i,\mathcal Z_i$ of (B.21), for every input $x$ and every vector $v$ in the support of party $i$'s reduced state: $W_i\hat\Pi^0_{i,x}v=(|00\rangle\langle00|\otimes1)W_iv$, $W_i\hat\Pi^2_{i,x}v=(|11\rangle\langle11|\otimes1)W_iv$, $W_i\mathcal Z_iv=(Z_{S_i}\otimes1)W_iv$, $W_i\mathcal X_iv=(X_{S_i}\otimes1)W_iv$ (B.22), $Z_{S}=|01\rangle\langle01|-|10\rangle\langle10|$, $X_S=|01\rangle\langle10|+|10\rangle\langle01|$ on $S_{iR}S_{iL}$ (B.23).
--
--   Differences from the source:
--   - correction: "the Hilbert space of each party decomposes into S ⊗ J … there exist local unitary operators U_{iR}, U_{iL} acting on S_{iR} ⊗ J_{iR}, S_{iL} ⊗ J_{iL}" → local isometries W_{iR} : H_{iR} → ℂ² ⊗ J_{iR}, W_{iL} : H_{iL} → ℂ² ⊗ J_{iL}; reason: a literal decomposition H = ℂ² ⊗ J fails: take the trusted strategy with H_{iR} = ℂ³ and the measurements extended to an unused basis vector (same distribution; ℂ³ is not ℂ² ⊗ J). Evidence: the proof works "up to local isometries" ((F.3), p. 31) and the paper's own (F.38). Excluded: nothing; every strategy covered by the printed claim is covered
--   - correction: (B.22) as operator identities on the whole local space → the identities hold on the support of party i's reduced state of the global state, for every input x; reason: changing Π̂ on a vector orthogonal to that support leaves the distribution unchanged, so whole-space identities cannot be derived; the paper's measurements act "on the support of the reduced state" ((F.19), p. 34). Excluded: nothing
--   - correction: (B.19) labels S_{iL}S_{(i+1)L} and J_{iL}J_{(i+1)L} → S_{iL}S_{(i+1)R} and J_{iL}J_{(i+1)R}; reason: typo: |ψ̂_i⟩ lives on (i_L, (i+1)_R) by (B.15), (F.3), (F.30), (F.45)
--   - reading: Σ φ̂_i = ϕ_l with the phase on |10⟩ in (B.19) (on |01⟩ in (F.30), (G.1)) → Σ φ̂_i ≡ ϕ_l (mod 2π), phase on |10⟩; reason: the two placements differ by φ̂ ↦ −φ̂ and a global phase absorbed into ζ_i; ϕ_l ∈ {0, π} equals −ϕ_l mod 2π
--   - reading: "any strategy with the same output distribution" (untrusted states and measurements Π̂) → `LocalQStrategy N` with unit states and PVMs, P̂(a|x) = P_trusted(a|x) for all a, x in the loop wiring; Π̂⁰, Π̂² identities for every input x; reason: the paper's M̂ are projector differences (B.20) and the self-test is "with no assumption on the dimension" (footnote 2); measurements for other senders are unused data
--   - encoding: complex Hilbert spaces H (C^{d} or separable infinite-dimensional), Hilbert tensor products H ⊗ H′, operators O ⊗ 1 → ℓ²(ι) = `L2 ι` for an index type ι (an orthonormal basis), ℓ²(ι) ⊗̂ ℓ²(κ) = ℓ²(ι × κ); O ⊗ 1, A ⊗ B applied slice by slice (`liftAt`, `applyParties`, `tensorApply`, `toL2`); reason: every complex Hilbert space is isometric to ℓ²(ι) for an orthonormal basis indexed by ι, and the isometry carries tensor products and local operators to these; same instances
--   - encoding: parties A, B, C (or 1, …, N) and sources α, β, γ; wirings l ∈ {ABC, ACB, AB, AC, BC}; party-based labels i_R (received half), i_L (own half) → 0-based indices Fin N (A, B, C = 0, 1, 2; party 1 = index 0); a wiring is a permutation σ, party i receiving the half L of source σ i (`wABC` = A←γ, B←α, C←β, …, `loopPerm N` = the loop 1→2→⋯→N→1); reason: a relabelling; the five wirings are the five non-identity permutations (p. 17)
--   - encoding: phase equations Σ φ = ϕ_l → ∃ k : ℤ, Σ φ = ϕ_l + 2πk; reason: phases enter only through e^{iφ}; equality modulo 2π is the meaning of the phase equations
-- source:
--   arXiv:2606.12363v1, Theorem B.2, pp. 21-22

import Mathlib
import Definitions.hex_7c.hex_a2.Def_FebitNonlocal_Basic
import Definitions.hex_26.hex_dd.Def_FebitNonlocal_Game
import Definitions.hex_3c.hex_0f.Def_FebitNonlocal_SelfTest

universe u

namespace FebitNonlocal

/-- **Theorem B.2** (Full qubit quantum self-testing for a fixed loop of size `N ≥ 3`;
arXiv:2606.12363v1, pp. 21-22; corrected: local isometries and relations on the support).
Fix the loop `1 → 2 → ⋯ → N → 1` (`loopPerm N`), phases `φ` with `Σᵢ φᵢ ≡ ϕ_l (mod 2π)`,
`ϕ_l ∈ {0, π}` (B.16), and the trusted strategy: sources (B.15), measurements (B.7) with (B.17)
for party `1` (index `0`) and (B.18) for the others. Every strategy `S` (Hilbert spaces of any
dimension) with the same output distribution in this loop is, up to local isometries, the trusted
one: there are junk spaces `J_{iL} = ℓ²(JO i)`, `J_{(i+1)R} = ℓ²(JS i)`, isometries
`W_{iL} : H_{iL} → ℂ² ⊗ J_{iL}`, `W_{(i+1)R} : H_{(i+1)R} → ℂ² ⊗ J_{(i+1)R}`, unit junk states
`ζᵢ` and phases `φ̂` with `Σ φ̂ᵢ ≡ ϕ_l (mod 2π)` such that
`(W_{iL} ⊗ W_{(i+1)R}) ψ̂ᵢ = (|01⟩ + e^{iφ̂ᵢ}|10⟩)/√2 ⊗ ζᵢ` (B.19), and, with
`Wᵢ = W_{iR} ⊗ W_{iL}`, `M̂^{(i)}_x = Π̂^{1₊}_{i,x} − Π̂^{1₋}_{i,x}` and `𝒳ᵢ, 𝒵ᵢ` of (B.21),
on the support of party `i`'s reduced state and for every input `x`:
`Wᵢ Π̂⁰ = (|00⟩⟨00| ⊗ 1) Wᵢ`, `Wᵢ Π̂² = (|11⟩⟨11| ⊗ 1) Wᵢ`, `Wᵢ 𝒵ᵢ = (Z_S ⊗ 1) Wᵢ`,
`Wᵢ 𝒳ᵢ = (X_S ⊗ 1) Wᵢ` (B.22)-(B.23). -/
theorem theorem_B_2 (N : ℕ) (hN : 3 ≤ N) (φ : Fin N → ℝ) (ϕ : ℝ) (hϕ : ϕ = 0 ∨ ϕ = Real.pi)
    (hsum : ∃ k : ℤ, ∑ i, φ i = ϕ + 2 * Real.pi * k)
    (S : LocalQStrategy.{u} N) (hS : S.IsValid)
    (hrep : ∀ (a : Fin N → Outcome) (x : Fin N → Fin 2),
      S.prob (loopPerm N) a x = (qubitStrategy φ (paperCoeffs N)).prob (loopPerm N) a x) :
    ∃ (JO JS : Fin N → Type u)
      (WO : ∀ θ, L2 (S.ιR θ) →ₗᵢ[ℂ] L2 (Fin 2 × JO θ))
      (WS : ∀ θ, L2 (S.ιL θ) →ₗᵢ[ℂ] L2 (Fin 2 × JS θ))
      (ζ : ∀ θ, L2 (JO θ × JS θ)) (φhat : Fin N → ℝ),
      (∀ θ, ‖ζ θ‖ = 1) ∧
      (∃ k : ℤ, ∑ θ, φhat θ = ϕ + 2 * Real.pi * k) ∧
      (∀ θ, tensorApply (WO θ).toContinuousLinearMap (WS θ).toContinuousLinearMap ⇑(S.ψ θ) =
        bellJunk (φhat θ) ⇑(ζ θ)) ∧
      ∀ (i : Fin N) (x : Fin 2),
        ∀ v ∈ factorSupport (Z := fun j => S.ιL (loopPerm N j) × S.ιR j) i
            (S.globalState (loopPerm N)),
          let W := tensorApply (WS (loopPerm N i)).toContinuousLinearMap
            (WO i).toContinuousLinearMap
          let M0 := condObs (S.meas i (loopPerm N i) 0)
          let M1 := condObs (S.meas i (loopPerm N i) 1)
          W ⇑(S.meas i (loopPerm N i) x .zero v) = sysProj (0, 0) (W ⇑v) ∧
          W ⇑(S.meas i (loopPerm N i) x .two v) = sysProj (1, 1) (W ⇑v) ∧
          W ⇑(Zobs (decide (i.val = 0)) M0 M1 v) = ZS (W ⇑v) ∧
          W ⇑(Xobs (decide (i.val = 0)) M0 M1 v) = XS (W ⇑v) := by sorry

end FebitNonlocal
