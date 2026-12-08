-- Prove2me | Theorems.hex_5f.hex_86.Thm_HaagEntropic_theorem_2_1
-- name    : HaagEntropic.theorem_2_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:31:15.845737+00:00
-- url     : https://prove2.me/theorems/5f866c4a-e74e-59c7-bea5-1b34307b730c
-- title:
--   Theorem 2.1 — Haag duality for a region $A$ of a spin system iff $\lim_R I(D_r:D_R^c\mid A_{r,R})_\omega$ vanishes
-- statement:
--   Let $\omega$ be a pure state on the quasi-local algebra $A_\Lambda=\bigotimes_\Lambda M_d(\mathbb C)$, $d\ge2$, of a lattice $\Lambda\subset\mathbb R^k$, $k\ge1$, with GNS representation $(\pi,\mathcal H,\Omega)$ and $M_X=\pi(A_X)''$. Let $A\subseteq\Lambda$ be a region with complement $B$, $x_0\in\mathbb R^k$, $D_r=\{x\in\Lambda:|x-x_0|\le r\}$ and $A_{r,R}=\{x\in A:r<|x-x_0|\le R\}$, $B_{r,R}$ likewise, and
--   $$I(D_r:D_R^c\mid A_{r,R})_\omega=S(D_r\cup A_{r,R})_\omega+S(D_r\cup B_{r,R})_\omega-S(A_{r,R})_\omega-S(B_{r,R})_\omega.\qquad(11)$$
--   The following are equivalent: (1) Haag duality $M_A=M_B'$; (2) $\lim_{R\to\infty}$ of (11) vanishes as $r\to\infty$; (3) $\lim_{R\to\infty}$ of (11) is zero for each $r>0$. The Lean statement holds for every $\Lambda\subset\mathbb R^k$ whose balls around $x_0$ are finite.
--
--   Differences from the source:
--   - generalization: Λ ⊂ ℝ^k a lattice → any Λ ⊂ ℝ^k whose balls D_r around x₀ are all finite; reason: the proof only uses that each D_r is finite (so M_{D_r} is a finite type I factor); every lattice has finite balls
--   - encoding: states on the quasi-local C*-algebra ⊗_Λ M_d(ℂ) and its GNS representation → compatible families of states on the local matrix algebras A_S (S finite) and compatible unital *-representations; M_X = bicommutant of ⋃_{S ⊆ X finite} π(A_S); reason: a state / representation of the norm closure is determined by, and determines, such a compatible family; bicommutants ignore norm closure
--   - encoding: S(X)_ω := S(M_X)_Ω for a finite region X → von Neumann entropy (natural log) of the density matrix of ω restricted to A_X; reason: π restricted to the simple algebra A_X is a faithful representation onto M_X and ω_X = ⟨Ω, π(·) Ω⟩; same value
--   - encoding: lim_{r→∞} lim_{R→∞} (11) = 0 → there is L with (11) → L(r) as R → ∞ for every r > 0 and L(r) → 0 as r → ∞; reason: the double limit presupposes the inner limits (they exist by Lemma 4.2 applied to the balls)
--   - encoding: Haag duality in the GNS representation of ω → the statement for an arbitrary GNS triple (ℋ, π, Ω) of ω; reason: GNS triples are unitarily equivalent, so the condition does not depend on the triple
-- source:
--   arXiv:2609.13550v2, Theorem 2.1, p. 4 (PDF page 4)

import Mathlib
import Definitions.hex_18.hex_c8.Def_HaagEntropic_Spin

/-!
Theorem 2.1 of Liu and van Luijk, arXiv:2609.13550v2, p. 4 (Haag duality in spin systems).
-/

namespace HaagEntropic

open Filter Topology

/-- Theorem 2.1 (p. 4). Let `ω` be a pure state on `A_Λ = ⊗_Λ M_d(ℂ)` (`d ≥ 2`, `Λ ⊂ ℝ^k`,
`k ≥ 1`, every ball `D_r` of `Λ` around `x₀` finite) with GNS triple `(ℋ, π, Ω)`, `A ⊆ Λ` a region
and `B = Aᶜ`. The following are equivalent:
(1) Haag duality `M_A = M_B′`;
(2) `lim_{r→∞} lim_{R→∞} I(D_r : D_Rᶜ | A_{r,R})_ω = 0` (the inner limits exist for `r > 0`);
(3) `lim_{R→∞} I(D_r : D_Rᶜ | A_{r,R})_ω = 0` for each `r > 0`. -/
theorem theorem_2_1 {k d : ℕ} (hk : 1 ≤ k) (hd : 2 ≤ d) (Λ : Set (EuclideanSpace ℝ (Fin k)))
    (x₀ : EuclideanSpace ℝ (Fin k)) (hfin : ∀ r : ℝ, (ballRegion Λ x₀ r).Finite)
    (A : Set Λ) (ω : QLState Λ d) (hpure : ω.IsPure)
    {ℋ : Type*} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
    (π : QLRep Λ d ℋ) (Ω : ℋ) (hGNS : IsGNS ω π Ω) :
    List.TFAE
      [HaagDualityRegion π A,
       ∃ L : ℝ → ℝ, (∀ r : ℝ, 0 < r → Tendsto (fun R => cmiBall ω A x₀ r R) atTop (𝓝 (L r))) ∧
         Tendsto L atTop (𝓝 0),
       ∀ r : ℝ, 0 < r → Tendsto (fun R => cmiBall ω A x₀ r R) atTop (𝓝 0)] := by sorry

end HaagEntropic
