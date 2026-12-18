-- Prove2me | Theorems.hex_a1.hex_1f.Thm_FullyConnectedAreaLaw_lemma_3
-- name    : FullyConnectedAreaLaw.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:27:30.662659+00:00
-- url     : https://prove2.me/theorems/a11feeaa-746c-56c6-93d2-db46b82763e6
-- title:
--   Lemma 3 — ‖⟨ϕ₀|H́_{i,i^c}|ϕ₀⟩_{i^c}‖ ≤ (2^{2k+3}g₁/λ₀)(δ_Rob/Δ)^{1/2}
-- statement:
--   Standing model: $n$ qudits on $\Lambda=\{1,\dots,n\}$ of local dimension $d<n$; $H=\sum_{Z\subseteq\Lambda}h_Z$ with every $h_Z$ Hermitian, supported on $Z$ and $h_Z=0$ for $|Z|>k$; $\|h_{\{i\}}\|\le g_0$ for every $i$ and $\sum_{Z\ni i,i'}\|h_Z\|\le g_1/n$ for every $i\ne i'$ (S.5); $\bar g=g_0+g_1$; $\Omega$ a unit vector with $H\Omega=E_0\Omega$ and $\langle\psi,(H-E_0)\psi\rangle\ge\Delta\|\psi\|^2$ for all $\psi\perp\Omega$, $\Delta>0$; $\gamma=6k^2$; norms of operators are operator norms, logarithms natural.
--
--   Let $|0\rangle_j$ be a top eigenvector of $\rho_j$ at every site $j$ and $\delta$ a bound on every $\rho_j$-preserving local energy shift at every site (e.g. $\delta=\delta_{\rm Rob}$). At a site $i$, with $\lambda_0=\langle0|\rho_i|0\rangle^{1/2}$, $|\phi_0\rangle_{i^c}=(\langle0|_i\otimes1)|\Omega\rangle/\lambda_0$ and $\acute H_{i,i^c}$ the RE cross term (S.135):
--   $$\|\langle\phi_0|\acute H_{i,i^c}|\phi_0\rangle_{i^c}\|\le\frac{2^{2k+3}g_1}{\lambda_0}\left(\frac{\delta}{\Delta}\right)^{1/2}.$$
--
--   Differences from the source:
--   - generalization: H|Ω⟩ = 0 (Eq. (S.7)) → HΩ = E₀Ω for an arbitrary real E₀; reason: the statement is invariant under shifting H by a constant (absorbed into h_∅, which (S.5) does not constrain); E₀ = 0 is the paper's case
--   - generalization: Δ is the spectral gap of the nondegenerate ground state → Δ > 0 is any lower bound on the gap: ⟨ψ,(H−E₀)ψ⟩ ≥ Δ‖ψ‖² for all ψ ⊥ Ω; reason: the proofs use only (H−E₀)(1−Π_Ω) ≥ Δ(1−Π_Ω) (Eq. (S.48)); taking Δ equal to the gap gives the paper's statement
--   - reading: Σ_{Z∋i,i'} ‖h_Z‖ ≤ g₁/n for all i, i' ∈ Λ (S.5) → for all i ≠ i'; reason: at i = i' the bound would read Σ_{Z∋i}‖h_Z‖ ≤ g₁/n, contradicting the derivation of (S.6), which sums the pair bound over i' ∈ i^c
--   - encoding: unique (nondegenerate) ground state |Ω⟩ → unit vector Ω with HΩ = E₀Ω and the gap inequality on Ω^⊥ (IsGappedGroundState); reason: with Δ > 0 this is exactly nondegeneracy of the lowest eigenvalue together with the gap bound; no instance changes
--   - encoding: |0⟩_i the Schmidt vector of largest coefficient across i|i^c (footnote *1, (S.65)) → e_i any unit vector maximizing ⟨e,ρ_i e⟩ (IsMeanField), quantified over every such choice; reason: the Schmidt vectors at i are the eigenvectors of ρ_i; when the top eigenvalue is degenerate every choice is covered
--   - generalization: δ_Rob (Definition 1) → any δ with IsRobustAt H Ω j δ at every site j; reason: δ_Rob bounds every local energy shift at every site, so δ = δ_Rob is an instance
--   - encoding: ⟨ϕ₀|H́_{i,i^c}|ϕ₀⟩_{i^c} → (1_i ⊗ ⟨ϕ₀|) H́_{i,i^c} (1_i ⊗ |ϕ₀⟩) as a d × d matrix (condElem); reason: the partial matrix element over i^c is an operator on site i
-- source:
--   D. Kim and T. Kuwahara, Quantum complexity and generalized area law in fully connected models, arXiv:2411.02140v3, Lemma 3, SI p. 16 (PDF 27)

import Mathlib
import Definitions.hex_7c.hex_06.Def_FullyConnectedAreaLaw_Basic
import Definitions.hex_e6.hex_a0.Def_FullyConnectedAreaLaw_Model
import Definitions.hex_6b.hex_4e.Def_FullyConnectedAreaLaw_Robustness
import Definitions.hex_a0.hex_63.Def_FullyConnectedAreaLaw_RE

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

namespace FullyConnectedAreaLaw

open Classical

/-- **Lemma 3** (conditional cross interaction). arXiv:2411.02140v3, Lemma 3, SI p. 16 (PDF 27).

Standing model as in Lemma 2. Let `e_j` be a top eigenvector of `ρ_j` at every site `j` (the
mean-field vectors `|0⟩_j`) and `δ` a robustness bound valid at every site (e.g. `δ_Rob`). At
site `i`, with `λ₀ = ⟨0|ρ_i|0⟩^{1/2}` and `|ϕ₀⟩_{i^c}` the normalized Schmidt partner of `|0⟩_i`:
`‖⟨ϕ₀|H́_{i,i^c}|ϕ₀⟩_{i^c}‖ ≤ (2^{2k+3} g₁ / λ₀) (δ/Δ)^{1/2}`. -/
theorem lemma_3 {n d k : ℕ} (g0 g1 : ℝ) (h : Finset (Fin n) → Op n d)
    (hdn : d < n) (hloc : IsKLocalFamily k h) (hkac : KacBound g0 g1 h)
    (Ω : Vec n d) (E0 Δ : ℝ) (hΔ : 0 < Δ) (hgs : IsGappedGroundState (ham h) Ω E0 Δ)
    (e : Fin n → Fin d → ℂ) (hmf : IsMeanField Ω e)
    (δ : ℝ) (hrob : ∀ j : Fin n, IsRobustAt (ham h) Ω j δ) (i : Fin n) :
    opNorm (condElem (reCross e h i) i (phi0 Ω e i)) ≤
      (2 ^ (2 * k + 3) * g1 / lambda0 Ω e i) * Real.sqrt (δ / Δ) := by sorry

end FullyConnectedAreaLaw
