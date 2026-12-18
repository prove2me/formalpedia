-- Prove2me | Theorems.hex_8b.hex_3d.Thm_FullyConnectedAreaLaw_lemma_2
-- name    : FullyConnectedAreaLaw.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:26:20.846488+00:00
-- url     : https://prove2.me/theorems/8b3d37af-dcee-5a4c-844a-2c47689cf945
-- title:
--   Lemma 2 — gap–variance trade-off Var_Ω(A_L)·Δ ≤ 18k_A²k(k+k_A) ḡ|L|; γ_k = 6k²
-- statement:
--   Standing model: $n$ qudits on $\Lambda=\{1,\dots,n\}$ of local dimension $d<n$; $H=\sum_{Z\subseteq\Lambda}h_Z$ with every $h_Z$ Hermitian, supported on $Z$ and $h_Z=0$ for $|Z|>k$; $\|h_{\{i\}}\|\le g_0$ for every $i$ and $\sum_{Z\ni i,i'}\|h_Z\|\le g_1/n$ for every $i\ne i'$ (S.5); $\bar g=g_0+g_1$; $\Omega$ a unit vector with $H\Omega=E_0\Omega$ and $\langle\psi,(H-E_0)\psi\rangle\ge\Delta\|\psi\|^2$ for all $\psi\perp\Omega$, $\Delta>0$; $\gamma=6k^2$; norms of operators are operator norms, logarithms natural.
--
--   Let $L\subseteq\Lambda$, $k_A\in\mathbb N$, and let $A_L=\sum_{Z\subseteq L,|Z|\le k_A}a_Z$ be Hermitian, each $a_Z$ supported on $Z$, with $\sum_{Z\ni i}\|a_Z\|\le1$ for every $i\in L$ (Eq. (S.44)). Then
--   $$\mathrm{Var}_\Omega(A_L)\cdot\Delta\le\gamma_{k_A}^2\bar g|L|,\qquad\gamma_{k_A}^2=18k_A^2k(k+k_A),$$
--   with $\mathrm{Var}_\Omega(A_L)=\langle\Omega|A_L^2|\Omega\rangle-\langle\Omega|A_L|\Omega\rangle^2$, and $\gamma_k=\sqrt{18k^2k(k+k)}=6k^2=\gamma$.
--
--   Differences from the source:
--   - generalization: H|Ω⟩ = 0 (Eq. (S.7)) → HΩ = E₀Ω for an arbitrary real E₀; reason: the statement is invariant under shifting H by a constant (absorbed into h_∅, which (S.5) does not constrain); E₀ = 0 is the paper's case
--   - generalization: Δ is the spectral gap of the nondegenerate ground state → Δ > 0 is any lower bound on the gap: ⟨ψ,(H−E₀)ψ⟩ ≥ Δ‖ψ‖² for all ψ ⊥ Ω; reason: the proofs use only (H−E₀)(1−Π_Ω) ≥ Δ(1−Π_Ω) (Eq. (S.48)); taking Δ equal to the gap gives the paper's statement
--   - reading: Σ_{Z∋i,i'} ‖h_Z‖ ≤ g₁/n for all i, i' ∈ Λ (S.5) → for all i ≠ i'; reason: at i = i' the bound would read Σ_{Z∋i}‖h_Z‖ ≤ g₁/n, contradicting the derivation of (S.6), which sums the pair bound over i' ∈ i^c
--   - encoding: unique (nondegenerate) ground state |Ω⟩ → unit vector Ω with HΩ = E₀Ω and the gap inequality on Ω^⊥ (IsGappedGroundState); reason: with Δ > 0 this is exactly nondegeneracy of the lowest eigenvalue together with the gap bound; no instance changes
--   - reading: Z ⊂ L in (S.44) → Z ⊆ L; reason: the paper uses ⊂ for inclusion throughout (A_L is supported on L)
--   - encoding: Var_Ω(A_L) = ⟨Ω|A_L²|Ω⟩ − ⟨Ω|A_L|Ω⟩² → Re⟨Ω|A_L²|Ω⟩ − (Re⟨Ω|A_L|Ω⟩)²; reason: both expectations are real for Hermitian A_L
--   - reading: 'an arbitrary ground state |Ω⟩' of H → the nondegenerate ground state of the standing assumption (main text p. 2); reason: the paper assumes throughout that H has a nondegenerate ground state, and the proof's (S.48) uses (H−E₀)(1−Π_Ω) ≥ Δ(1−Π_Ω) with Π_Ω = |Ω⟩⟨Ω|, which holds only for a nondegenerate ground state
-- source:
--   D. Kim and T. Kuwahara, Quantum complexity and generalized area law in fully connected models, arXiv:2411.02140v3, Lemma 2, SI p. 6 (PDF 17)

import Mathlib
import Definitions.hex_7c.hex_06.Def_FullyConnectedAreaLaw_Basic
import Definitions.hex_e6.hex_a0.Def_FullyConnectedAreaLaw_Model

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

namespace FullyConnectedAreaLaw

open Classical

/-- **Lemma 2** (gap–variance trade-off). arXiv:2411.02140v3, Lemma 2, SI p. 6 (PDF 17).

Standing model: `n` qudits of dimension `d < n`, `H = Σ_Z h_Z` a `k`-local Hamiltonian with
(S.5), `Ω` a nondegenerate ground state of `H` (energy `E₀`) with gap at least `Δ > 0`.
Let `A_L = Σ_{Z ⊆ L, |Z| ≤ k_A} a_Z` be Hermitian, each `a_Z` supported on `Z`, with
`Σ_{Z ∋ i} ‖a_Z‖ ≤ 1` for all `i ∈ L` (Eq. (S.44)). Then
`Var_Ω(A_L) · Δ ≤ γ_{k_A}² ḡ |L|` with `γ_{k_A}² = 18 k_A² k (k + k_A)`, and `γ_k = 6k² = γ`. -/
theorem lemma_2 {n d k : ℕ} (g0 g1 : ℝ) (h : Finset (Fin n) → Op n d)
    (hdn : d < n) (hloc : IsKLocalFamily k h) (hkac : KacBound g0 g1 h)
    (Ω : Vec n d) (E0 Δ : ℝ) (hΔ : 0 < Δ) (hgs : IsGappedGroundState (ham h) Ω E0 Δ)
    (L : Finset (Fin n)) (kA : ℕ) (a : Finset (Fin n) → Op n d)
    (ha_supp : ∀ Z, IsSupportedOn (a Z) Z)
    (ha_zero : ∀ Z : Finset (Fin n), ¬ (Z ⊆ L ∧ Z.card ≤ kA) → a Z = 0)
    (ha_ext : ∀ i ∈ L,
      ∑ Z ∈ (Finset.univ.filter fun Z : Finset (Fin n) => i ∈ Z), opNorm (a Z) ≤ 1)
    (ha_herm : (∑ Z : Finset (Fin n), a Z).IsHermitian) :
    ((expect ((∑ Z : Finset (Fin n), a Z) * (∑ Z : Finset (Fin n), a Z)) Ω).re
        - (expect (∑ Z : Finset (Fin n), a Z) Ω).re ^ 2) * Δ
      ≤ 18 * (kA : ℝ) ^ 2 * k * (k + kA) * gbar g0 g1 * L.card ∧
    Real.sqrt (18 * (k : ℝ) ^ 2 * k * (k + k)) = gammaK k := by sorry

end FullyConnectedAreaLaw
