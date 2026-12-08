-- Prove2me | Theorems.hex_b1.hex_d2.Thm_FebitNonlocal_lemma_F_3
-- name    : FebitNonlocal.lemma_F_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:13:32.828768+00:00
-- url     : https://prove2.me/theorems/b1d24801-3624-55c1-a045-8d59b2fe8079
-- title:
--   Lemma F.3 — $\mathcal Z_i$ acts as $Z_{S_i}\otimes1_{J_i}$ on the conditional subspace $H^{\rm cond}_i$
-- statement:
--   **Setting of Section F.** A fixed loop $1\to2\to\cdots\to N\to1$ of $N\ge3$ parties, phases $\varphi$ with $\sum_i\varphi_i\equiv\phi_l\pmod{2\pi}$, $\phi_l\in\{0,\pi\}$; an untrusted strategy in the partially self-tested form of [SBB23] on spaces $(S_{iR}\otimes J_{iR})\otimes(S_{iL}\otimes J_{iL})$, $S\cong\mathbb C^2$: sources $|\hat\psi_i\rangle=(|01\rangle_{S_{iL}S_{(i+1)R}}|\zeta^c_i\rangle+|10\rangle|\zeta^a_i\rangle)/\sqrt2$ (F.3) with unit junk states, projective measurements whose coarse-grained elements are $\hat\Pi^0=|00\rangle\langle00|\otimes1$, $\hat\Pi^2=|11\rangle\langle11|\otimes1$, $\hat\Pi^{1_+}+\hat\Pi^{1_-}=(|01\rangle\langle01|+|10\rangle\langle10|)\otimes1$ for every input (F.4), and reproducing the trusted distribution of Theorem B.2 (sources (B.15), measurements (B.7) with (B.17) for party $1$, (B.18) for the others). $\mathcal X_i,\mathcal Z_i$ are (F.14), $H^{\rm cond}_i$ is (F.21) with the junk supports (F.22).
--
--   **Statement.** For every party $i$, $\mathcal Z_i|_{H^{\rm cond}_i}=(Z_{S_i}\otimes1_{J_i})|_{H^{\rm cond}_i}$ (F.23), $Z=|01\rangle\langle01|-|10\rangle\langle10|$ on $S_{iR}S_{iL}$.
--
--   Differences from the source:
--   - reading: Lemma stated inside the proof of Theorem B.2 with its hypotheses implicit ("the conditional subspace", the [SBB23] form, the trusted probabilities used in Supplemental Material K) → explicit hypotheses: N ≥ 3, phases Σ φ ≡ ϕ_l, ϕ_l ∈ {0, π}, and `P.SectionFSetting φ` (unit junk states, PVMs, sources (F.3) and coarse-grained measurements (F.4) on the image spaces ℂ² ⊗ J, reproduction of the trusted distribution of Theorem B.2); reason: the paper's Section F context (pp. 30-34); "up to local isometries" in (F.3) is absorbed by writing the strategy on the image spaces; nothing is added
--   - encoding: complex Hilbert spaces H (C^{d} or separable infinite-dimensional), Hilbert tensor products H ⊗ H′, operators O ⊗ 1 → ℓ²(ι) = `L2 ι` for an index type ι (an orthonormal basis), ℓ²(ι) ⊗̂ ℓ²(κ) = ℓ²(ι × κ); O ⊗ 1, A ⊗ B applied slice by slice (`liftAt`, `applyParties`, `tensorApply`, `toL2`); reason: every complex Hilbert space is isometric to ℓ²(ι) for an orthonormal basis indexed by ι, and the isometry carries tensor products and local operators to these; same instances
--   - encoding: parties A, B, C (or 1, …, N) and sources α, β, γ; wirings l ∈ {ABC, ACB, AB, AC, BC}; party-based labels i_R (received half), i_L (own half) → 0-based indices Fin N (A, B, C = 0, 1, 2; party 1 = index 0); a wiring is a permutation σ, party i receiving the half L of source σ i (`wABC` = A←γ, B←α, C←β, …, `loopPerm N` = the loop 1→2→⋯→N→1); reason: a relabelling; the five wirings are the five non-identity permutations (p. 17)
--   - encoding: phase equations Σ φ = ϕ_l → ∃ k : ℤ, Σ φ = ϕ_l + 2πk; reason: phases enter only through e^{iφ}; equality modulo 2π is the meaning of the phase equations
-- source:
--   arXiv:2606.12363v1, Lemma F.3, p. 34

import Mathlib
import Definitions.hex_7c.hex_a2.Def_FebitNonlocal_Basic
import Definitions.hex_26.hex_dd.Def_FebitNonlocal_Game
import Definitions.hex_3c.hex_0f.Def_FebitNonlocal_SelfTest

universe u

namespace FebitNonlocal

/-- **Lemma F.3** (arXiv:2606.12363v1, p. 34). In the setting of Section F (the fixed loop of
`N ≥ 3` parties of Theorem B.2 with `Σ φᵢ ≡ ϕ_l`, `ϕ_l ∈ {0, π}`; an untrusted strategy in the
[SBB23] partially self-tested form (F.3)-(F.4) reproducing the trusted distribution), for every
party `i` the operator `𝒵ᵢ` acts trivially on the junk within the conditional subspace:
`𝒵ᵢ|_{H^cond_i} = (Z_{Sᵢ} ⊗ 1_{Jᵢ})|_{H^cond_i}` (F.23), `Z = |01⟩⟨01| − |10⟩⟨10|` on `S_{iR}S_{iL}`. -/
theorem lemma_F_3 (N : ℕ) (hN : 3 ≤ N) (φ : Fin N → ℝ) (ϕ : ℝ) (hϕ : ϕ = 0 ∨ ϕ = Real.pi)
    (hsum : ∃ k : ℤ, ∑ i, φ i = ϕ + 2 * Real.pi * k)
    (P : PartialFormStrategy.{u} N) (hP : P.SectionFSetting φ) :
    ∀ i, ∀ v ∈ P.Hcond i, ⇑(P.Z i v) = ZS ⇑v := by sorry

end FebitNonlocal
