-- Prove2me | Theorems.hex_78.hex_9e.Thm_HKOT23_pure_tomography_finite_precision
-- name    : HKOT23.pure_tomography_finite_precision
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-11-27T12:18:43.324654+00:00
-- url     : https://prove2.me/theorems/789e5294-7094-4b2b-86a6-f28f65071633
-- title:
--   Theorem C.1 — finite-register interface needed by KNdW26 (open)
-- statement:
--   For $b\ge1$, $d=2^b$, and $0<\tau\le1/2$, construct a nonadaptive single-copy basis-measurement protocol, fixed before the unknown unit vector, using $O(d/\tau)$ copies and $\operatorname{poly}(b)\log(1/\tau)$ gates per basis circuit. The normalized complex estimate has overlap at least $1-\tau$ with probability at least $1-d^{-100}$. The statement additionally certifies an actual coherent basis-selection circuit with total size $O(m\operatorname{poly}(b)\log(1/\tau))$, finite classical seed length, finite fixed-point readout, and $\operatorname{poly}(d,1/\tau)$ reversible classical postprocessing. This derived downstream interface is distinct from the printed accuracy-independent classical-processing claim in C.1, which remains a separate target.
-- source:
--   Haah et al., https://arxiv.org/pdf/2302.14066v2, Theorem C.1, Appendix C, PDF pp.38–40; finite-precision convention of Footnote 4; explicit derived interface for KNdW26 Theorem 5.6

import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography

set_option autoImplicit false

namespace HKOT23

/-- The finite-precision interface needed by KNdW26. Its classical bound is
poly(d,1/τ); the printed accuracy-independent classical bound in C.1 is a
separate formalization target. No proof of this declaration is asserted. -/
theorem pure_tomography_finite_precision :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ,
      ∀ b : ℕ, 1 ≤ b → ∀ τ : ℝ, 0 < τ → τ ≤ 1/2 →
      ∃ m : ℕ, ∃ P : PureTomography b m,
        P.HasSelectionSemantics ∧
        (m : ℝ) ≤ C*(2:ℝ)^b/τ ∧
        (P.seedBits : ℝ) ≤ C*(2:ℝ)^b/τ*(b+1)^k*(1+Real.log (1/τ)) ∧
        (∀ r j, ((P.basisCircuit r j).size : ℝ) ≤
          C*(b+1)^k*(1+Real.log (1/τ))) ∧
        (P.selection.size : ℝ)+(P.seedBits : ℝ) ≤
          C*(m:ℝ)*(b+1)^k*(1+Real.log (1/τ)) ∧
        (P.post.size : ℝ) ≤ C*((2:ℝ)^b/τ)^k ∧
        (P.width : ℝ)+(P.fractionalBits : ℝ) ≤ C*(1+Real.log ((2:ℝ)^b/τ))^k ∧
        ∀ u : EuclideanSpace ℂ (QAlgorithms.Qubits b), ‖u‖=1 →
          1-((2:ℝ)^b)⁻¹^100 ≤ P.success u τ := by sorry

end HKOT23
