-- Prove2me | Theorems.hex_c9.hex_1c.Thm_BBDisclosure_Total_equation_17_existence
-- name    : BBDisclosure.Total.equation_17_existence
-- status  : Disproved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:03:28.615378+00:00
-- url     : https://prove2.me/theorems/c91cb7af-a681-5365-bef0-87f638f09877
-- title:
--   Existence of a symmetric SPE under behavior-based disclosure (eq. (17))
-- statement:
--   Let $0<c<5/36$, where $c$ is the per-unit cost of quality disclosure. In the two-period Hotelling game with **behavior-based disclosure**, a symmetric subgame-perfect equilibrium exists.
--
--   Concretely, there is a full strategy profile consisting of
--
--   1. a second-period equilibrium (separate disclosure thresholds and prices for each firm's old and new customers) at **every** first-period share $x\in[0,1]$, and
--   2. a first-period share function $x(p_{a1},p_{b1})$ solving the consumers' indifference condition (15) at every pair of nonnegative first-period prices,
--
--   together with a common first-period price $p^*$ such that neither firm can gain by deviating to any nonnegative first-period price, given the continuation play.
--
--   This is the existence half of equation (17): combined with the uniqueness half (every symmetric equilibrium has the price in (17) and share $\tfrac12$), it yields (17).
--
--   **Formalization Note.** The statement is `∃ s : SPE_BBD, IsSymSPE_BBD c s` with the platform definitions `Def_BBDisclosure_Total_Game` and `Def_BBDisclosure_Total_Stage2`; deviations range over all nonnegative first-period prices.
-- source:
--   Zhang and Li, Retention or Acquisition? Behavior-Based Quality Disclosure, Management Sci. 71(10) (2025) 8510–8525, DOI 10.1287/mnsc.2022.01081, p. 8519, equation (17) (existence of the symmetric equilibrium it describes; global deviations checked in the paper's Online Appendix)

import Mathlib
import Definitions.hex_ba.hex_ba.Def_BBDisclosure_Total_Stage2
import Definitions.hex_07.hex_7a.Def_BBDisclosure_Total_Game

namespace BBDisclosure.Total

theorem equation_17_existence (c : ℝ) (hc0 : 0 < c) (hc : c < 5 / 36) :
    ∃ s : SPE_BBD, IsSymSPE_BBD c s := by sorry

end BBDisclosure.Total
