-- Prove2me | Theorems.hex_59.hex_b0.Thm_IdentifyControl_corollary_5_4
-- name    : IdentifyControl.corollary_5_4
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:00:15.274681+00:00
-- url     : https://prove2.me/theorems/59b0b3d6-0130-540e-838c-a11b7416617c
-- title:
--   Corollary 5.4 — oracle-polynomial minimum-weight identifying set for matroid bases
-- statement:
--   There is an (oracle-)polynomial-time algorithm that, given $w\in\mathbb R^E$ and a matroid $M$ on $E$ through an independence oracle, computes an identifying set $S$ for the set $X$ of incidence vectors of the bases of $M$ minimizing $w^\top\chi_S$.
--
--   Formally: one real-RAM program and one exponent $c$ such that for every $m$, every matroid $M$ on $\{0,\dots,m-1\}$ (accessible only through the independence oracle) and every real $w$, the program halts within $m^c+c$ steps and outputs an identifying set of minimum weight.
--
--   Differences from the source:
--   - reading: 'X is the set of incidence vectors of a matroid M' → X is the set of incidence vectors of the bases of M; reason: the X of Theorem 5.3, which the proof applies
--   - encoding: an algorithm running in (oracle-)polynomial time on real input → one program of the deterministic unit-cost real RAM (IdentifyControl.RealRAM; integer constants, exact field operations and comparisons on reals, index arithmetic without multiplication, unit-cost oracle calls) with input layout weightInput with indepOracle M, halting within |E|^c + c steps on every input; reason: real data have no finite binary code; the real RAM is the standard model for strongly (oracle-)polynomial algorithms and allows no floor or packing tricks
-- source:
--   Klimm and Matuschke, When to Identify Is to Control: On the Controllability of Combinatorial Optimization Problems, arXiv:2602.16311v1, Corollary 5.4, p. 17 (PDF 18)

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_74.hex_e8.Def_IdentifyControl_Polymatroid
import Definitions.hex_8e.hex_d5.Def_IdentifyControl_RealRAM
import Definitions.hex_03.hex_f8.Def_IdentifyControl_RAMInputs

set_option autoImplicit false

namespace IdentifyControl

/-- **Corollary 5.4** (Klimm and Matuschke, arXiv:2602.16311v1, Corollary 5.4, p. 17 (PDF 18)).
There is an (oracle-)polynomial-time algorithm solving `min {wᵀχ_S : S is identifying for X}`, where
`w ∈ ℝ^E` and `X` is the set of incidence vectors of (the bases of) a matroid `M` given by an
independence oracle.

**Formalization Note** "Incidence vectors of a matroid" is read as incidence vectors of its bases
(the `X` of Theorem 5.3). A real-RAM program (`Def_IdentifyControl_RealRAM`) receiving `m = |E|`
and `w` (`weightInput`) and accessing `M` only through `indepOracle M`; one program halts within
`m^c + c` steps (oracle calls cost one step) for every matroid `M` on `Fin m` with ground set
`Fin m` and every real `w`, and outputs an identifying set of minimum weight. -/
theorem corollary_5_4 :
    ∃ (P : Program) (c : ℕ), ∀ (m : ℕ) (M : Matroid (Fin m)), M.E = Set.univ →
      ∀ w : Fin m → ℝ,
        HaltsWithin P (indepOracle M) (weightInput w).1 (weightInput w).2 (m ^ c + c) ∧
        IsIdentifying (basesX M)
          (outputSet P (indepOracle M) (weightInput w).1 (weightInput w).2 (m ^ c + c) m) ∧
        ∀ S' : Finset (Fin m), IsIdentifying (basesX M) S' →
          ∑ e ∈ outputSet P (indepOracle M) (weightInput w).1 (weightInput w).2 (m ^ c + c) m,
              w e ≤ ∑ e ∈ S', w e := by sorry

end IdentifyControl
