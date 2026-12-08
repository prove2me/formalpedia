-- Prove2me | Theorems.hex_c6.hex_cc.Thm_FullyConnectedAreaLaw_theorem_2
-- name    : FullyConnectedAreaLaw.theorem_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:27:13.949833+00:00
-- url     : https://prove2.me/theorems/c6cc34f6-1bac-56d7-9f8d-ba058c978d5e
-- title:
--   Theorem 2 — ‖Π_{>z}Ω‖ ≤ C₁e^{−C₂√z} for z ≥ z̃ (n ≥ n₀)
-- statement:
--   Standing model: $n$ qudits on $\Lambda=\{1,\dots,n\}$ of local dimension $d<n$; $H=\sum_{Z\subseteq\Lambda}h_Z$ with every $h_Z$ Hermitian, supported on $Z$ and $h_Z=0$ for $|Z|>k$; $\|h_{\{i\}}\|\le g_0$ for every $i$ and $\sum_{Z\ni i,i'}\|h_Z\|\le g_1/n$ for every $i\ne i'$ (S.5); $\bar g=g_0+g_1$; $\Omega$ a unit vector with $H\Omega=E_0\Omega$ and $\langle\psi,(H-E_0)\psi\rangle\ge\Delta\|\psi\|^2$ for all $\psi\perp\Omega$, $\Delta>0$; $\gamma=6k^2$; norms of operators are operator norms, logarithms natural.
--
--   Assume $n\ge n_0=(12\gamma g_1d^2/\Delta)^2\,8\bar g/\Delta$ (S.84), and let $|0\rangle_i$ be a top eigenvector of $\rho_i$ at every site (defining $M=\sum_iQ_i$). With $\eta=2^{2k+4}\bar g$, $\tilde z=2^{12}\gamma^2d^4(\bar g/\Delta)^3$ (S.85), $C_1=2+16e^{\tilde z/k}$ and $C_2=[4\Delta/((\tilde z+2k)(16e\eta k+\Delta))]^{1/2}$ (S.87): for every $z\ge\tilde z$,
--   $$\|\Pi_{>z}|\Omega\rangle\|\le C_1e^{-C_2\sqrt z}.$$
--
--   Differences from the source:
--   - generalization: H|Ω⟩ = 0 (Eq. (S.7)) → HΩ = E₀Ω for an arbitrary real E₀; reason: the statement is invariant under shifting H by a constant (absorbed into h_∅, which (S.5) does not constrain); E₀ = 0 is the paper's case
--   - generalization: Δ is the spectral gap of the nondegenerate ground state → Δ > 0 is any lower bound on the gap: ⟨ψ,(H−E₀)ψ⟩ ≥ Δ‖ψ‖² for all ψ ⊥ Ω; reason: the proofs use only (H−E₀)(1−Π_Ω) ≥ Δ(1−Π_Ω) (Eq. (S.48)); taking Δ equal to the gap gives the paper's statement
--   - reading: Σ_{Z∋i,i'} ‖h_Z‖ ≤ g₁/n for all i, i' ∈ Λ (S.5) → for all i ≠ i'; reason: at i = i' the bound would read Σ_{Z∋i}‖h_Z‖ ≤ g₁/n, contradicting the derivation of (S.6), which sums the pair bound over i' ∈ i^c
--   - encoding: unique (nondegenerate) ground state |Ω⟩ → unit vector Ω with HΩ = E₀Ω and the gap inequality on Ω^⊥ (IsGappedGroundState); reason: with Δ > 0 this is exactly nondegeneracy of the lowest eigenvalue together with the gap bound; no instance changes
--   - encoding: |0⟩_i the Schmidt vector of largest coefficient across i|i^c (footnote *1, (S.65)) → e_i any unit vector maximizing ⟨e,ρ_i e⟩ (IsMeanField), quantified over every such choice; reason: the Schmidt vectors at i are the eigenvectors of ρ_i; when the top eigenvalue is degenerate every choice is covered
--   - reading: z ≥ z̃ → every real z ≥ z̃; reason: z̃ is real and Π_{>z} is defined for real z (S.82); the proof's (S.101)-(S.103) hold for real z
-- source:
--   D. Kim and T. Kuwahara, Quantum complexity and generalized area law in fully connected models, arXiv:2411.02140v3, Theorem 2, SI p. 9 (PDF 20)

import Mathlib
import Definitions.hex_7c.hex_06.Def_FullyConnectedAreaLaw_Basic
import Definitions.hex_e6.hex_a0.Def_FullyConnectedAreaLaw_Model
import Definitions.hex_6b.hex_4e.Def_FullyConnectedAreaLaw_Robustness
import Definitions.hex_0e.hex_b6.Def_FullyConnectedAreaLaw_Deviation

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

namespace FullyConnectedAreaLaw

open Classical

/-- **Theorem 2** (stretched-exponential concentration of local deviations).
arXiv:2411.02140v3, Theorem 2, SI p. 9 (PDF 20).

Standing model as in Lemma 2, `n ≥ n₀ := (12γg₁d²/Δ)² · 8ḡ/Δ`, and `e_i` any top eigenvector of
`ρ_i` at every site (the mean-field vectors `|0⟩_i` defining `M = Σ_i Q_i`). With
`η = 2^{2k+4}ḡ`, `z̃ = 2^{12}γ²d⁴(ḡ/Δ)³`, `C₁ = 2 + 16e^{z̃/k}`,
`C₂ = [4Δ/((z̃ + 2k)(16eηk + Δ))]^{1/2}`: for every `z ≥ z̃`, `‖Π_{>z}|Ω⟩‖ ≤ C₁ e^{−C₂√z}`. -/
theorem theorem_2 {n d k : ℕ} (g0 g1 : ℝ) (h : Finset (Fin n) → Op n d)
    (hdn : d < n) (hloc : IsKLocalFamily k h) (hkac : KacBound g0 g1 h)
    (Ω : Vec n d) (E0 Δ : ℝ) (hΔ : 0 < Δ) (hgs : IsGappedGroundState (ham h) Ω E0 Δ)
    (hn : nZero k d g0 g1 Δ ≤ n)
    (e : Fin n → Fin d → ℂ) (hmf : IsMeanField Ω e) :
    ∀ z : ℝ, zTilde k d g0 g1 Δ ≤ z →
      vnorm (piGt e z *ᵥ Ω) ≤ C1 k d g0 g1 Δ * Real.exp (-(C2 k d g0 g1 Δ * Real.sqrt z)) := by sorry

end FullyConnectedAreaLaw
