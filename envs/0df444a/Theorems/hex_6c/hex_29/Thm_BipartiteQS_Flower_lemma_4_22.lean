-- Prove2me | Theorems.hex_6c.hex_29.Thm_BipartiteQS_Flower_lemma_4_22
-- name    : BipartiteQS.Flower.lemma_4_22
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:06:14.830748+00:00
-- url     : https://prove2.me/theorems/6c291341-8744-543f-9cf4-fa81fbde0117
-- title:
--   Lemma 4.22 — channel uncertainty relation χ(Λ(E₀)) + χ(Λ(E₁)) ≤ I(τ; Λ)
-- statement:
--   Let $G$ be a finite abelian group labelling the basis $\{|i\rangle\}$ of $\mathbb C^G$, $d=|G|$, and let $U$ be a Fourier transform of $G$ (for $G=\mathbb Z_d$ the Fourier transform of dimension $d$; for $G=\mathbb Z_2^\ell$, $U=H^{\otimes\ell}$). Then for every CPTP map $\Lambda$ from $\mathbb C^G$ to any finite-dimensional output space,
--   $$\chi(\Lambda(E_0))+\chi(\Lambda(E_1))\le I(\tau;\Lambda),$$
--   where $E_0=\{\tfrac1d,|i\rangle\}$, $E_1=\{\tfrac1d,U|i\rangle\}$, $\tau=\mathbb 1/d$ and $I(\tau;\Lambda)=S(\tau)+S(\Lambda(\tau))-S((\mathbb 1\otimes\Lambda)(|\psi_d\rangle\langle\psi_d|))$ (entropies in bits).
--
--   Differences from the source:
--   - generalization: U the Fourier transform of Z_d, or more generally of a finite Abelian group labelling the ensemble E_0 (e.g. H^⊗ℓ for Z_2^ℓ) → IsFourierTransform U: U h g = χ_g(h)/√|G| for some bijection g ↦ χ_g of a finite abelian group G (|G| = d) onto its characters, not required to be a group isomorphism; reason: specializes to the discrete Fourier transform of Z_d (χ_g(h) = e^{2πigh/d}) and to H^⊗ℓ (χ_g(h) = (−1)^{g·h}); any such U is the Fourier transform with its columns relabelled, which leaves the set of states of E_1 unchanged, so the quantities in the statement (functions of that set, or of the flower state up to the local controlled relabelling on AA′ and BB′) are the same
--   - encoding: finite-dimensional Hilbert space H with basis {|i⟩}_{i=1..d}; CPTP maps Λ with output in a potentially different Hilbert space; entropies in bits (p. xviii) → basis indexed by G with d = Fintype.card G; Λ : QAlgorithms.Superop G K with QAlgorithms.IsChannel Λ (finite normalised Kraus family) for an arbitrary finite type K; published QAlgorithms.vnEntropy (base 2); reason: every finite-dimensional Hilbert space is ℂ^K for a finite type K; finite Kraus families are exactly the CPTP maps; same instances
--   - encoding: |ψ_d⟩ a maximally entangled state in dimension d purifying τ → maxEntangled G = |ψ_d⟩⟨ψ_d| for |ψ_d⟩ = d^{-1/2} Σ_i |i⟩|i⟩, reference first; reason: all purifications of τ on a d-dimensional reference differ by a reference unitary, which does not change S((𝟙⊗Λ)ψ); same values
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Lemma 4.22, p. 144

import Mathlib
import Definitions.hex_0f.hex_e4.Def_BipartiteQS_Flower_IsFourierTransform
import Definitions.hex_d4.hex_53.Def_BipartiteQS_Flower_Ensembles

noncomputable section

namespace BipartiteQS.Flower

open QAlgorithms

/-- Lemma 4.22 (Channel Uncertainty Relation), Christandl 2006, arXiv:quant-ph/0604183v1,
p. 144: for the Fourier transform `U` of a finite abelian group `G` labelling the basis
(`d = |G|`) and every CPTP map `Λ` with any finite-dimensional output,
`χ(Λ(E_0)) + χ(Λ(E_1)) ≤ I(τ; Λ)`. -/
theorem lemma_4_22 {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (U : Matrix G G ℂ) (hU : IsFourierTransform U)
    {K : Type} [Fintype K] [DecidableEq K] (Λ : Superop G K) (hΛ : IsChannel Λ) :
    chiE0 Λ + chiE1 U Λ ≤ channelMutualInfo Λ := by sorry

end BipartiteQS.Flower
