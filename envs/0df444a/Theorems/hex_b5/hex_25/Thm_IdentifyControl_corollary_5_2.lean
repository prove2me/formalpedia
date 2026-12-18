-- Prove2me | Theorems.hex_b5.hex_25.Thm_IdentifyControl_corollary_5_2
-- name    : IdentifyControl.corollary_5_2
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:59:39.976322+00:00
-- url     : https://prove2.me/theorems/b525c92f-cb3e-595c-9dbe-b815b3c06afb
-- title:
--   Corollary 5.2 — oracle-polynomial minimum-weight identifying set for a polymatroid base polyhedron
-- statement:
--   There is an (oracle) polynomial-time algorithm that, given $w\in\mathbb R^E$ and a polymatroid rank function $f$ on $E$ through a value oracle, computes an identifying set $S$ for $X=B(f)$ minimizing $w^\top\chi_S$.
--
--   Formally: one real-RAM program and one exponent $c$ such that for every $m$, every polymatroid rank function $f$ on $\{0,\dots,m-1\}$ (accessible only through the value oracle) and every real $w$, the program halts within $m^c+c$ steps (oracle calls counting one step) and outputs an identifying set for $B(f)$ of minimum weight.
--
--   Differences from the source:
--   - encoding: an algorithm running in (oracle-)polynomial time on real input → one program of the deterministic unit-cost real RAM (IdentifyControl.RealRAM; integer constants, exact field operations and comparisons on reals, index arithmetic without multiplication, unit-cost oracle calls) with input layout weightInput with valueOracle f, halting within |E|^c + c steps on every input; reason: real data have no finite binary code; the real RAM is the standard model for strongly (oracle-)polynomial algorithms and allows no floor or packing tricks
-- source:
--   Klimm and Matuschke, When to Identify Is to Control: On the Controllability of Combinatorial Optimization Problems, arXiv:2602.16311v1, Corollary 5.2, p. 16 (PDF 17)

import Mathlib
import Definitions.hex_c0.hex_49.Def_IdentifyControl_Controlling
import Definitions.hex_74.hex_e8.Def_IdentifyControl_Polymatroid
import Definitions.hex_7a.hex_5f.Def_PolyContract_IsRankFunction
import Definitions.hex_8e.hex_d5.Def_IdentifyControl_RealRAM
import Definitions.hex_03.hex_f8.Def_IdentifyControl_RAMInputs

set_option autoImplicit false

namespace IdentifyControl

/-- **Corollary 5.2** (Klimm and Matuschke, arXiv:2602.16311v1, Corollary 5.2, p. 16 (PDF 17)).
There is an (oracle) polynomial-time algorithm solving `min {wᵀχ_S : S is identifying for X}` when
`w ∈ ℝ^E` and `X = B(f)` is a polymatroid given by a value oracle for `f`.

**Formalization Note** A real-RAM program (`Def_IdentifyControl_RealRAM`) receiving `m = |E|` and
`w` (`weightInput`) and accessing `f` only through `valueOracle f`; every instruction, an oracle
call included, costs one step, and one program halts within `m^c + c` steps for every polymatroid
rank function `f` on `Fin m` (the published `PolyContract.IsRankFunction`) and every real `w`. Its
output is an identifying set for `B(f)` of minimum weight. -/
theorem corollary_5_2 :
    ∃ (P : Program) (c : ℕ), ∀ (m : ℕ) (f : Finset (Fin m) → ℝ),
      PolyContract.IsRankFunction f → ∀ w : Fin m → ℝ,
        HaltsWithin P (valueOracle f) (weightInput w).1 (weightInput w).2 (m ^ c + c) ∧
        IsIdentifying (baseP f)
          (outputSet P (valueOracle f) (weightInput w).1 (weightInput w).2 (m ^ c + c) m) ∧
        ∀ S' : Finset (Fin m), IsIdentifying (baseP f) S' →
          ∑ e ∈ outputSet P (valueOracle f) (weightInput w).1 (weightInput w).2 (m ^ c + c) m,
              w e ≤ ∑ e ∈ S', w e := by sorry

end IdentifyControl
