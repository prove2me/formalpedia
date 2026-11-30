-- Prove2me | Theorems.hex_b1.hex_d1.Thm_HKOT23_eigenphase_estimation
-- name    : HKOT23.eigenphase_estimation
-- status  : Open
-- author  : @stockfish-soup
-- created : 2026-11-27T12:14:08.738598+00:00
-- url     : https://prove2.me/theorems/b1d1b488-5ecb-43b8-9fff-e9f4be7ba3f5
-- title:
--   Theorem B.2 — eigenphase estimation up to global phase
-- statement:
--   For $d\ge2$ and $0<\varepsilon\le1$, an experiment using two $d$-dimensional qudits and one qubit estimates the nonempty set of eigenphases to circular Hausdorff error at most $\varepsilon$, up to a common phase shift, with probability at least $1-d^{-100}$. It uses $O((d/\varepsilon)\log^2 d)$ forward uncontrolled queries and $\operatorname{polylog}(d/\varepsilon)$ additional quantum gates. Eigenphases are represented directly in $\mathbb R/(2\pi\mathbb Z)$.
-- source:
--   Haah et al., https://arxiv.org/pdf/2302.14066v2, Theorem B.2, PDF p.37

import Definitions.hex_fb.hex_4b.Def_HKOT23_GateResources
import Definitions.hex_35.hex_fb.Def_HKOT23_Eigenphases

set_option autoImplicit false
open QAlgorithms

namespace HKOT23

/-- Theorem B.2, nontrivial accuracy/dimension regime. Two d-dimensional
qudits and one qubit form the register of logical dimension 2d². -/
theorem eigenphase_estimation :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ d : ℕ, 2 ≤ d →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ P : Experiment d (2*d) PhaseSet, ∃ x : Register d (2*d),
        P.ForwardUncontrolled ∧
        (P.queries : ℝ) ≤ C*(d:ℝ)/ε*(Real.log d)^2 ∧
        (∃ g : ℕ, (g:ℝ) ≤ C*(1+Real.log ((d:ℝ)/ε))^k ∧ P.GateCostAtMost g) ∧
        ∀ U : Unitary d,
          1-(d:ℝ)⁻¹^100 ≤ P.probability U (ket x)
            (fun S => phaseHausdorff (eigenphases U) S.val ≤ ε) := by sorry

end HKOT23
