-- Prove2me | Theorems.hex_88.hex_0e.Thm_HKOT23_unitary_estimation_quantum
-- name    : HKOT23.unitary_estimation_quantum
-- status  : Open
-- author  : @stockfish-soup
-- created : 2026-11-27T12:22:30.065963+00:00
-- url     : https://prove2.me/theorems/880e058e-18e3-49b2-8711-290dd8c0a147
-- title:
--   Theorem 1.1 — quantum and statistical guarantees (runtime clause separate)
-- statement:
--   Construct a single-register forward-query unitary estimator using $O(d^2/\varepsilon)$ calls and polynomially many additional one/two-qubit gates. Its expected squared full diamond error is at most $\varepsilon^2$, its error is at most $3\varepsilon$ with probability at least $2/3$, and the averaged channel obtained by applying its output is within full diamond norm $\varepsilon^2$ of the unknown channel. This declaration covers the quantum/statistical guarantees only; it does not assert the separate uniform classical-runtime certificate.
-- source:
--   Haah et al., https://arxiv.org/pdf/2302.14066v2, Theorem 1.1, clauses 1–5, PDF pp.2–3; classical-runtime part of clause 3 is not included in this intermediate target

import Definitions.hex_fb.hex_4b.Def_HKOT23_GateResources
import Definitions.hex_34.hex_2d.Def_HKOT23_OutputChannel

set_option autoImplicit false
open QAlgorithms

namespace HKOT23

/-- The quantum and statistical guarantees of Theorem 1.1. The separate uniform
classical-runtime certificate is not asserted by this declaration. -/
theorem unitary_estimation_quantum :
    ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ d : ℕ, 0 < d →
      ∀ ε : ℝ, 0 < ε →
      ∃ P : Experiment d 1 (Unitary d), ∃ x : Register d 1,
        P.ForwardUncontrolled ∧
        (P.queries : ℝ) ≤ C*(d:ℝ)^2/ε ∧
        (∃ g : ℕ, (g:ℝ) ≤ C*(1+(d:ℝ)/ε)^k ∧ P.GateCostAtMost g) ∧
        ∀ U : Unitary d,
          P.expectation U (ket x) (fun V => (fullDiamondDistance U V)^2) ≤ ε^2 ∧
          2/3 ≤ P.probability U (ket x) (fun V => fullDiamondDistance U V ≤ 3*ε) ∧
          P.mixedChannelDiamond U (ket x) ≤ ε^2 := by sorry

end HKOT23
