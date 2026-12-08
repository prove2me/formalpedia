-- Prove2me | Theorems.hex_90.hex_78.Thm_RazborovPerm_theorem_permanent
-- name    : RazborovPerm.theorem_permanent
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:21.798655+00:00
-- url     : https://prove2.me/theorems/907869a6-cab4-546c-ac32-256d59f68718
-- title:
--   Theorem — $L^+_{f_m}\ge m^{(1/16-\varepsilon)\log_2 m}$ for the logical permanent
-- statement:
--   Let $f_m$ be the logical permanent of an $m\times m$ Boolean matrix. Then for any $\varepsilon>0$ there is $m_0$ such that for every $m\ge m_0$, every monotone network realizing $f_m$ has at least $m^{(1/16-\varepsilon)\log_2 m}$ vertices: $L^+_{f_m}\ge m^{(1/16-\varepsilon)\log_2 m}$.
--
--   Differences from the source:
--   - generalization: networks (2): each gate has two incoming edges from two vertices of smaller index, the output w* = w_t has out-degree 0 → straight-line programs: a gate may read the same vertex twice and the output may be any vertex (an input or a gate); t(S) still counts the n variable inputs, the two constant inputs and every gate; reason: every network of the paper is such a program with the same t(S), so the statement for the larger class implies the paper's
--   - encoding: L⁺_{f_m} ≥ m^{(1/16−ε) log₂ m} → every network S realizing f_m has t(S) ≥ m^{(1/16−ε) log₂ m}; reason: L⁺_{f_m} is the minimum of t(S) over realizing networks, which exist since f_m is monotone; the two forms are equivalent
--   - encoding: for sufficiently large m → ∃ m₀, ∀ m ≥ m₀; log₂ = Real.logb 2 and a real power; reason: same statement
--   - encoding: variables x_ij and edges e_ij = (v_i, w_j), 1 ≤ i, j ≤ m → the pair (i, j) : Fin m × Fin m (0-based); reason: a relabelling of the m² variables, same instances
-- source:
--   Razborov, Math. Notes 37 (1985), Theorem (unnumbered, Sec. 3, PDF 8), p. 492

import Mathlib
import Definitions.hex_85.hex_f2.Def_RazborovPerm_Network
import Definitions.hex_41.hex_94.Def_RazborovPerm_Permanent

set_option autoImplicit false

namespace RazborovPerm

/-- Theorem (Razborov, Math. Notes 37 (1985), Sec. 3, p. 492). Let `fₘ` be the logical permanent of
an `m × m` Boolean matrix. Then for any `ε > 0`, for sufficiently large `m`,
`L⁺_{fₘ} ≥ m^{(1/16 − ε) log₂ m}`: every monotone network realizing `fₘ` has at least
`m^{(1/16 − ε) log₂ m}` vertices (inputs included). -/
theorem theorem_permanent (ε : ℝ) (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ S : MonotoneNetwork (Fin m × Fin m),
      S.Realizes (logicalPermanent m) →
        (m : ℝ) ^ ((1 / 16 - ε) * Real.logb 2 m) ≤ (S.size : ℝ) := by sorry

end RazborovPerm
