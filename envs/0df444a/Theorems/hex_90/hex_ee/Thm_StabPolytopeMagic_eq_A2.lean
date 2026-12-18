-- Prove2me | Theorems.hex_90.hex_ee.Thm_StabPolytopeMagic_eq_A2
-- name    : StabPolytopeMagic.eq_A2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:34:44.701069+00:00
-- url     : https://prove2.me/theorems/90ee7a73-b098-5172-9bc0-ef6684fcb34c
-- title:
--   Eq. (A2) (proof of Theorem 1) — $K_n^\circ=-d(\Lambda_n-I/d)$, the inradius is attained at the origin, $r_{\mathrm{in}}(K_n)=1/\sqrt{d(dQ_d-1)}$
-- statement:
--   Let $n\ge1$, $d=2^n$, all geometry in the traceless Hermitian space with the Hilbert–Schmidt norm. Then:
--
--   (a) the polar of the centred stabilizer polytope is $K_n^\circ=-d(\Lambda_n-I/d)$;
--
--   (b) the inradius of $K_n$ is attained by a ball centred at the origin: if $Z+rB_2^m\subseteq K_n$ then $rB_2^m\subseteq K_n$;
--
--   (c) $$r_{\mathrm{in}}(K_n)=\frac{1}{\max_{X\in K_n^\circ}\|X\|_2}=\frac{1}{\sqrt{d(dQ_d-1)}}\qquad(A2).$$
--
--   Differences from the source:
--   - encoding: geometry (balls, inradius, polar, volume, gauge, Gaussian vectors, facets) in the (d²−1)-dimensional real space of traceless Hermitian operators with the Hilbert–Schmidt inner product → the same objects in Coord n = EuclideanSpace ℝ {σ ≠ I} through the normalized Pauli coordinates X ↦ (Re Tr(P_σ X)/√d)_{σ≠I}; reason: this coordinate map is a linear isometry of the traceless Hermitian space onto ℝ^{d²−1} (Pauli orthogonality Tr(P_σP_τ) = dδ_{στ}), so every metric, volume-ratio, polar and face notion is transported unchanged
--   - encoding: max_{X∈K_n°} ‖X‖₂ → sSup of the norms over the polar; reason: the polar is compact (K_n contains a ball about 0), so the supremum is the maximum
-- source:
--   Z. Liu and Z.-W. Liu, arXiv:2609.03944v3, Eq. (A2) (proof of Theorem 1), p. 7

import Definitions.hex_b0.hex_49.Def_StabPolytopeMagic_StabilizerPolytope

set_option autoImplicit false

namespace StabPolytopeMagic

open MeasureTheory Filter Topology Matrix

/-- Eq. (A2) (proof of Theorem 1), arXiv:2609.03944v3, p. 7 (dual formulation). In the traceless
Hermitian space: (a) the polar of `K_n` is `K_n° = −d(Λ_n − I/d)`; (b) the inradius of `K_n` is
attained by a ball centred at the origin (any inscribed ball `Z + r B` yields `r B ⊆ K_n`);
(c) `r_in(K_n) = 1/max_{X ∈ K_n°} ‖X‖₂ = 1/√(d(d Q_d − 1))`. -/
theorem eq_A2 (n : ℕ) (hn : 1 ≤ n) :
    polar (K n) = pauliCoord n '' ((fun A => (-((2 : ℂ) ^ n)) • (A - maxMixed n)) '' Lambda n) ∧
    (∀ (z : Coord n) (r : ℝ), 0 ≤ r → Metric.closedBall z r ⊆ K n →
      Metric.closedBall 0 r ⊆ K n) ∧
    inradius (K n) = 1 / sSup ((fun X => ‖X‖) '' polar (K n)) ∧
    inradius (K n) = 1 / Real.sqrt ((2 : ℝ) ^ n * ((2 : ℝ) ^ n * Q n - 1)) := by sorry

end StabPolytopeMagic
