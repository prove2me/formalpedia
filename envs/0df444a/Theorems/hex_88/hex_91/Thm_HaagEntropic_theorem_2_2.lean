-- Prove2me | Theorems.hex_88.hex_91.Thm_HaagEntropic_theorem_2_2
-- name    : HaagEntropic.theorem_2_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:34:25.619389+00:00
-- url     : https://prove2.me/theorems/88910d10-55bc-5668-8816-9d174d7f3982
-- title:
--   Theorem 2.2 — half-chain Haag duality iff zero entropy density
-- statement:
--   Let $\omega$ be a translation-invariant pure state on $A_{\mathbb Z}=\bigotimes_{\mathbb Z}M_d(\mathbb C)$ with GNS representation $(\pi,\mathcal H,\Omega)$. Then half-chain Haag duality $M_{(-\infty,0]}=M_{(0,\infty)}'$ holds if and only if the entropy density $s=\lim_nS([0,n))_\omega/n$ is zero.
--
--   Differences from the source:
--   - generalization: local dimension d ≥ 2 (opening of Section 2, p. 4) → any d; reason: for d = 1 the algebra is ℂ and the statement holds trivially, for d = 0 there is no state; specializes to d ≥ 2
--   - encoding: states on the quasi-local C*-algebra ⊗_Λ M_d(ℂ) and its GNS representation → compatible families of states on the local matrix algebras A_S (S finite) and compatible unital *-representations; M_X = bicommutant of ⋃_{S ⊆ X finite} π(A_S); reason: a state / representation of the norm closure is determined by, and determines, such a compatible family; bicommutants ignore norm closure
--   - encoding: S(X)_ω := S(M_X)_Ω for a finite region X → von Neumann entropy (natural log) of the density matrix of ω restricted to A_X; reason: π restricted to the simple algebra A_X is a faithful representation onto M_X and ω_X = ⟨Ω, π(·) Ω⟩; same value
--   - encoding: the entropy density s is zero → S_n / n → 0; reason: the limit s exists [64]; s = 0 iff S_n/n → 0
--   - encoding: Haag duality in the GNS representation of ω → the statement for an arbitrary GNS triple (ℋ, π, Ω) of ω; reason: GNS triples are unitarily equivalent
-- source:
--   arXiv:2609.13550v2, Theorem 2.2, p. 8 (PDF page 8)

import Mathlib
import Definitions.hex_18.hex_c8.Def_HaagEntropic_Spin
import Definitions.hex_7e.hex_9c.Def_HaagEntropic_Chain

/-!
Theorem 2.2 of Liu and van Luijk, arXiv:2609.13550v2, p. 8 (half-chain Haag duality and entropy
density).
-/

namespace HaagEntropic

/-- Theorem 2.2 (p. 8): for a translation-invariant pure state `ω` on `A_ℤ` with GNS triple
`(ℋ, π, Ω)`, half-chain Haag duality `M_{(−∞,0]} = M_{(0,∞)}′` holds if and only if the entropy
density `s = lim_n S_n / n` is zero. -/
theorem theorem_2_2 {d : ℕ} (ω : QLState ℤ d) (hpure : ω.IsPure) (hti : IsTranslationInvariant ω)
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (π : QLRep ℤ d ℋ) (Ω : ℋ) (hGNS : IsGNS ω π Ω) :
    HaagDualityRegion π (Set.Iic (0 : ℤ)) ↔ ZeroEntropyDensity ω := by sorry

end HaagEntropic
