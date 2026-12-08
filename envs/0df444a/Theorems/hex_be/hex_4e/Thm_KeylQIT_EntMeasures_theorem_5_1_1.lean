-- Prove2me | Theorems.hex_be.hex_4e.Thm_KeylQIT_EntMeasures_theorem_5_1_1
-- name    : KeylQIT.EntMeasures.theorem_5_1_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:20:21.560369+00:00
-- url     : https://prove2.me/theorems/be4e7846-c67b-5165-80cc-94ac303928de
-- title:
--   Theorem 5.1.1 (Nielsen) — a pure state is LOCC-convertible into another iff its Schmidt coefficients are majorized by the other's
-- statement:
--   Let $\mathcal H,\mathcal K$ be finite dimensional and let $\psi,\varphi\in\mathcal H\otimes\mathcal K$ be unit vectors with Schmidt decompositions $\psi=\sum_j\lambda_j^{1/2}e_j\otimes e_j'$ and $\varphi=\sum_j\mu_j^{1/2}f_j\otimes f_j'$, the Schmidt coefficients $\lambda=(\lambda_1\ge\dots\ge\lambda_M>0)$ and $\mu=(\mu_1\ge\dots\ge\mu_N>0)$ in decreasing order. Then there is an LOCC channel $T$ on $\mathcal H\otimes\mathcal K$ with $T(|\psi\rangle\langle\psi|)=|\varphi\rangle\langle\varphi|$ if and only if $\lambda\prec\mu$, i.e.
--   $$\sum_{j=1}^k\lambda_j\le\sum_{j=1}^k\mu_j\qquad\text{for all }k=1,\dots,\min(M,N).$$
--
--   Differences from the source:
--   - encoding: ψ = Σ_j λ_j^{1/2} e_j ⊗ e'_j, φ = Σ_j μ_j^{1/2} f_j ⊗ f'_j ∈ H ⊗ K with their Schmidt coefficients λ, μ → unit vectors ψ, φ on a × b (published DHRUniq.IsUnitVec) and their Schmidt coefficients DHRUniq.schmidtCoeffs (the nonzero eigenvalues of tr_K|ψ⟩⟨ψ|, with multiplicity, in decreasing order); reason: the λ_j of any Schmidt decomposition are the eigenvalues of the reduced state (Proposition 2.2.1, Corollary 2.2.2); zero coefficients are dropped
--   - encoding: λ ≺ μ: Σ_{j≤k} λ_j ≤ Σ_{j≤k} μ_j for k = 1, …, min(M, N), λ, μ in decreasing order (5.4) → DHRUniq.Majorizes (schmidtCoeffs φ) (schmidtCoeffs ψ): for every k ≤ min of the two lengths, the sum of the first k entries of λ is at most that of μ; reason: (5.4) verbatim, with M, N the numbers of nonzero coefficients; padding with zeros gives an equivalent condition, since both vectors sum to 1
--   - encoding: ψ can be transformed into φ via a LOCC operation → ∃ T : Matrix (a × b) (a × b) ℂ → Matrix (a × b) (a × b) ℂ, IsLOCC T ∧ T(|ψ⟩⟨ψ|) = |φ⟩⟨φ|; reason: a deterministic exact transformation of states of H ⊗ K by one LOCC channel; a sequence of LOCC operations is again one (IsLOCC is closed under composition)
--   - encoding: finite dimensional Hilbert spaces H, K → H = ℂ^a, K = ℂ^b for finite types a, b; reason: every finite dimensional Hilbert space is unitarily isomorphic to ℂ^a for a finite type a
--   - encoding: LOCC channel T in the Heisenberg picture (Subsection 3.2.6: chains of local instruments and parameter dependent operations, (3.55)), acting on states as T* → the published WildeQIT.EntManip.IsLOCC on maps of density matrices (Schrödinger picture): finite compositions of one-way rounds Σ_x F^x ⊗ G^x (an instrument on one side, a channel conditioned on its outcome on the other), intermediate dimensions arbitrary; reason: the chain (3.55) continued in both directions is a composition of such rounds, the earlier outcomes being kept in local classical registers; dropping particles is a partial trace, a channel with smaller output; T* is the Schrödinger dual of the unital T
--   - reading: 'If we allow Alice and Bob to drop some of their particles, i.e. the operations they perform need not be unital, we get a LOCC channel' (p. 36) → the LOCC channel is trace preserving (unital in the Heisenberg picture); only the branches of the instruments are trace non-increasing; reason: a channel is unital by Definition 2.3.1; Axiom E2 evaluates E at T(ρ), which must be a state, and (5.8), (5.11) compare T*(·) with normalized states
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Theorem 5.1.1, p. 64

import Mathlib
import Definitions.hex_fc.hex_ef.Def_DHRUniq_IsUnitVec
import Definitions.hex_3d.hex_f6.Def_DHRUniq_schmidtCoeffs
import Definitions.hex_7e.hex_62.Def_DHRUniq_Majorizes
import Definitions.hex_ce.hex_a5.Def_WildeQIT_EntManip_IsLOCC
import Definitions.hex_7d.hex_4b.Def_ObliviousRSP_pureState

namespace KeylQIT.EntMeasures

/-- **Theorem 5.1.1** (Keyl, *Fundamentals of Quantum Information Theory*,
arXiv:quant-ph/0202122v1, Theorem 5.1.1, p. 64; Nielsen). A pure state
`ψ = ∑_j λ_j^{1/2} e_j ⊗ e'_j ∈ H ⊗ K` can be transformed into another pure state
`φ = ∑_j μ_j^{1/2} f_j ⊗ f'_j ∈ H ⊗ K` via a LOCC operation iff the Schmidt coefficients of `ψ`
are majorized by those of `φ`, i.e. `λ ≺ μ` ((5.4): with `λ`, `μ` in decreasing order,
`∑_{j≤k} λ_j ≤ ∑_{j≤k} μ_j` for `k = 1, …, min(M, N)`).

`H = ℂ^a`, `K = ℂ^b`; `ψ`, `φ` are unit vectors (published `DHRUniq.IsUnitVec`), `|ψ⟩⟨ψ|` is the
published `ObliviousRSP.pureState`, LOCC channels are the published `WildeQIT.EntManip.IsLOCC`
(Schrödinger picture). The Schmidt coefficients `λ_j` (the squared Schmidt amplitudes, the
nonzero eigenvalues of the reduced state, in decreasing order) are the published
`DHRUniq.schmidtCoeffs`, and `λ ≺ μ` is the published `DHRUniq.Majorizes μ λ` (`μ` majorizes
`λ`). Both directions are stated. -/
theorem theorem_5_1_1 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ψ φ : a × b → ℂ) (hψ : DHRUniq.IsUnitVec ψ) (hφ : DHRUniq.IsUnitVec φ) :
    (∃ T : Matrix (a × b) (a × b) ℂ → Matrix (a × b) (a × b) ℂ,
        WildeQIT.EntManip.IsLOCC T ∧ T (ObliviousRSP.pureState ψ) = ObliviousRSP.pureState φ) ↔
      DHRUniq.Majorizes (DHRUniq.schmidtCoeffs φ) (DHRUniq.schmidtCoeffs ψ) := by sorry

end KeylQIT.EntMeasures
