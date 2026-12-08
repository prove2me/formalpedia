-- Prove2me | Theorems.hex_b9.hex_51.Thm_FullyConnectedAreaLaw_remark_S186
-- name    : FullyConnectedAreaLaw.remark_S186
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:28:15.743495+00:00
-- url     : https://prove2.me/theorems/b9515a73-cd23-5e5b-9bf5-8dc8cd62b5ef
-- title:
--   Remark after Theorem 3 (Eq. (S.186)) — uniform H: S_{A,B}(Ω) ≤ 2 log{(z̃+1)^{d−1} + 4^{d−1}C₁[2 + (2d)!/C₂^{2d}]}
-- statement:
--   Standing model: $n$ qudits on $\Lambda=\{1,\dots,n\}$ of local dimension $d<n$; $H=\sum_{Z\subseteq\Lambda}h_Z$ with every $h_Z$ Hermitian, supported on $Z$ and $h_Z=0$ for $|Z|>k$; $\|h_{\{i\}}\|\le g_0$ for every $i$ and $\sum_{Z\ni i,i'}\|h_Z\|\le g_1/n$ for every $i\ne i'$ (S.5); $\bar g=g_0+g_1$; $\Omega$ a unit vector with $H\Omega=E_0\Omega$ and $\langle\psi,(H-E_0)\psi\rangle\ge\Delta\|\psi\|^2$ for all $\psi\perp\Omega$, $\Delta>0$; $\gamma=6k^2$; norms of operators are operator norms, logarithms natural.
--
--   Assume $H$ is uniform. Then for every bipartition $\Lambda=A\cup B$,
--   $$S_{A,B}(|\Omega\rangle)\le2\log\mathfrak C_{1/2}=2\log\left\{(\tilde z+1)^{d-1}+4^{d-1}C_1\left[2+\frac{(2d)!}{C_2^{2d}}\right]\right\}.$$
--
--   Differences from the source:
--   - generalization: H|Ω⟩ = 0 (Eq. (S.7)) → HΩ = E₀Ω for an arbitrary real E₀; reason: the statement is invariant under shifting H by a constant (absorbed into h_∅, which (S.5) does not constrain); E₀ = 0 is the paper's case
--   - generalization: Δ is the spectral gap of the nondegenerate ground state → Δ > 0 is any lower bound on the gap: ⟨ψ,(H−E₀)ψ⟩ ≥ Δ‖ψ‖² for all ψ ⊥ Ω; reason: the proofs use only (H−E₀)(1−Π_Ω) ≥ Δ(1−Π_Ω) (Eq. (S.48)); taking Δ equal to the gap gives the paper's statement
--   - reading: Σ_{Z∋i,i'} ‖h_Z‖ ≤ g₁/n for all i, i' ∈ Λ (S.5) → for all i ≠ i'; reason: at i = i' the bound would read Σ_{Z∋i}‖h_Z‖ ≤ g₁/n, contradicting the derivation of (S.6), which sums the pair bound over i' ∈ i^c
--   - encoding: unique (nondegenerate) ground state |Ω⟩ → unit vector Ω with HΩ = E₀Ω and the gap inequality on Ω^⊥ (IsGappedGroundState); reason: with Δ > 0 this is exactly nondegeneracy of the lowest eigenvalue together with the gap bound; no instance changes
--   - reading: constant spectral gap Δ = Ω(1) → any fixed Δ > 0, for every n > d; reason: 𝔆_α is explicit in Δ, so the asymptotic phrase only says that Δ does not depend on n
-- source:
--   D. Kim and T. Kuwahara, Quantum complexity and generalized area law in fully connected models, arXiv:2411.02140v3, Remark after Theorem 3 (Eq. (S.186)), SI p. 20 (PDF 31)

import Mathlib
import Definitions.hex_7c.hex_06.Def_FullyConnectedAreaLaw_Basic
import Definitions.hex_e6.hex_a0.Def_FullyConnectedAreaLaw_Model
import Definitions.hex_13.hex_f3.Def_FullyConnectedAreaLaw_Symmetric

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

namespace FullyConnectedAreaLaw

open Classical

/-- **Remark after Theorem 3, Eq. (S.186)** (constant entanglement entropy).
arXiv:2411.02140v3, Remark, SI p. 20 (PDF 31).

Hypotheses of Theorem 3. For every bipartition `Λ = A ⊔ B`:
`S_{A,B}(|Ω⟩) ≤ 2 log{(z̃ + 1)^{d−1} + 4^{d−1} C₁ [2 + (2d)!/C₂^{2d}]}` (`= 2 log 𝔆_{1/2}`). -/
theorem remark_S186 {n d k : ℕ} (g0 g1 : ℝ) (h : Finset (Fin n) → Op n d)
    (hdn : d < n) (hloc : IsKLocalFamily k h) (hkac : KacBound g0 g1 h)
    (Ω : Vec n d) (E0 Δ : ℝ) (hΔ : 0 < Δ) (hgs : IsGappedGroundState (ham h) Ω E0 Δ)
    (huni : IsUniform (ham h)) (A : Finset (Fin n)) :
    entEntropy Ω A ≤
      2 * Real.log ((zTilde k d g0 g1 Δ + 1) ^ (d - 1) + 4 ^ (d - 1) * C1 k d g0 g1 Δ *
        (2 + ((2 * d).factorial : ℝ) / C2 k d g0 g1 Δ ^ (2 * d))) := by sorry

end FullyConnectedAreaLaw
