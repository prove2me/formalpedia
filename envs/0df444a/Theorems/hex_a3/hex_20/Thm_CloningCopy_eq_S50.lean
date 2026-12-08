-- Prove2me | Theorems.hex_a3.hex_20.Thm_CloningCopy_eq_S50
-- name    : CloningCopy.eq_S50
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:24:29.10783+00:00
-- url     : https://prove2.me/theorems/a320719d-020e-52e9-b9af-739618a34197
-- title:
--   Eq. (S50) — flat-spectrum bound $F(\rho_l^{\otimes(N+M)},\mathcal T(\rho_l^{\otimes N}))\le1-\frac{M(d-l)}{N/l+2\sqrt N+d+2M-2+M(d-l)}$
-- statement:
--   Let $d,N\ge0$, $M\ge1$ and $1\le l\le d$, and let $\rho_l=\Pi_l/l$ be the normalized projector onto the span of the first $l$ basis vectors of $\mathbb C^d$. Every CPTP map $\mathcal T:\mathrm{End}((\mathbb C^d)^{\otimes N})\to\mathrm{End}((\mathbb C^d)^{\otimes(N+M)})$ that is unitary-covariant and permutation-invariant satisfies
--
--   $$F\big(\rho_l^{\otimes(N+M)},\mathcal T(\rho_l^{\otimes N})\big)\le1-\frac{M(d-l)}{N/l+2\sqrt N+d+2M-2+M(d-l)},\qquad(\text{S50})$$
--
--   with $F$ the squared Uhlmann fidelity. This is the formal content of the statement that the lower bound already holds for states with a fixed flat spectrum.
--
--   Differences from the source:
--   - generalization: 1 ≤ l ≤ r (the l of the proof of Theorem S1, PDF 11-13) → every 1 ≤ l ≤ d; reason: r does not occur in (S50) and the derivation (S31)-(S50) uses only Lemma S7, valid for 1 ≤ l ≤ d; taking l ≤ r ≤ d gives the source
--   - encoding: permutation invariance (S13): input and output conditions separately → MixedCloning.Optimal.PermInvariant; reason: equivalent: take π = id or σ = id; conversely compose the two conditions
-- source:
--   Jeon, Sohn, Oh, Optimal copy complexity of quantum state cloning, arXiv:2608.24484v1, Supplemental Material, Eq. (S50) in the proof of Theorem S1, p. 7

import Mathlib
import Definitions.hex_22.hex_e6.Def_CloningCopy_Cloning

noncomputable section

open MixedCloning.Optimal
open scoped Matrix ComplexOrder

namespace CloningCopy

attribute [local instance] Classical.propDecidable

/-- Eq. (S50) (proof of Theorem S1, Supplemental Material, p. 7; PDF 13): every unitary-covariant,
permutation-invariant CPTP cloning map `T` satisfies, on the flat-spectrum state `ρ_l = Π_l/l`,
`F(ρ_l^{⊗(N+M)}, T(ρ_l^{⊗N})) ≤ 1 − M(d − l)/(N/l + 2√N + d + 2M − 2 + M(d − l))`, `1 ≤ l ≤ d`. -/
theorem eq_S50 (d N M l : ℕ) (hl : 1 ≤ l) (hld : l ≤ d) (hM : 1 ≤ M)
    (T : Cloner d N (N + M)) (hT : QAlgorithms.IsChannel T) (hU : UnitaryCovariant T)
    (hP : PermInvariant d N (N + M) T) :
    fidelity (tensorPower (N + M) (flatState d l)) (T (tensorPower N (flatState d l))) ≤
      1 - (M : ℝ) * ((d : ℝ) - l) /
        ((N : ℝ) / l + 2 * Real.sqrt N + d + 2 * M - 2 + M * ((d : ℝ) - l)) := by sorry

end CloningCopy
