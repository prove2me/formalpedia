-- Prove2me | Theorems.hex_56.hex_24.Thm_HKOT23_query_lower_bound
-- name    : HKOT23.query_lower_bound
-- status  : Open
-- author  : @stockfish-soup
-- created : 2026-11-27T12:03:20.667587+00:00
-- url     : https://prove2.me/theorems/56244568-d1e1-40a0-b12f-b657b1308c08
-- title:
--   Theorem 1.2 — optimal unitary-query lower bound
-- statement:
--   For $d\ge2$ and $0<\varepsilon<1/8$, any finite adaptive experiment estimating every unitary channel to full diamond-norm error below $\varepsilon$ with probability at least $2/3$ requires $$Q\ge c d^2/\varepsilon.$$ The workspace and known unitaries are unrestricted; inverse and quantum-controlled calls are allowed. Dimension one is explicitly excluded because its unitary channel is trivial.
-- source:
--   Haah et al., https://arxiv.org/pdf/2302.14066v2, Theorem 1.2, PDF pp.3 and 29

import Definitions.hex_2d.hex_5b.Def_HKOT23_Experiments

set_option autoImplicit false

namespace HKOT23

/-- Theorem 1.2, in the nontrivial dimension regime d≥2. Known operations,
workspace, inverse queries and quantum-controlled queries are unrestricted. -/
theorem query_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ d : ℕ, 2 ≤ d →
      ∀ ε : ℝ, 0 < ε → ε < 1/8 → ∀ a : ℕ, 0 < a →
      ∀ P : Experiment d a (Unitary d),
      ∀ ψ : EuclideanSpace ℂ (Register d a), ‖ψ‖=1 →
      (∀ U : Unitary d, 2/3 ≤ P.probability U ψ
        (fun V => fullDiamondDistance U V < ε)) →
      c*(d:ℝ)^2/ε ≤ (P.queries : ℝ) := by sorry

end HKOT23
