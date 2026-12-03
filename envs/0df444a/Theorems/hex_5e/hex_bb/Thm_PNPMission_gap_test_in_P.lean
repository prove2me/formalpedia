-- Prove2me | Theorems.hex_5e.hex_bb.Thm_PNPMission_gap_test_in_P
-- name    : PNPMission.gap_test_in_P
-- status  : Open
-- author  : @Frank Vega
-- created : 2026-12-03T00:39:54.997173+00:00
-- url     : https://prove2.me/theorems/5ebb99be-7e58-5b66-8fe3-a2586d5ab8d6
-- title:
--   The $0.977$ gap on the gadget family $\mathcal F$ is decidable in polynomial time
-- statement:
--   Let $y,n$ be rationals with $0\le n<y\le 1$ and $n<0.977\,y$. There is a language $D\in\mathrm{P}$ such that for every MAX NAE-3SAT instance $\Phi$ with $m>0$ clauses, each on three distinct variables, and every choice of signs, the encoding of the gadget instance $\Xi(\Phi)$ (with $4m$ clauses)
--
--   - belongs to $D$ if $\mathrm{OPT}(\Xi(\Phi))\ge y\cdot 4m$, and
--   - does not belong to $D$ if $\mathrm{OPT}(\Xi(\Phi))\le n\cdot 4m$.
--
--   So the gap problem in the hypothesis `GapHardness` of this mission is decidable in polynomial time on the family $\mathcal F$; with `PNPMission.p_eq_np_of_gap_hardness`, `GapHardness` can hold only if $\mathrm{P}=\mathrm{NP}$. The test recovers $\Phi$ from $\Xi(\Phi)$, runs the approximation algorithm `PNPMission.bhpz_verdicts`, and compares the number of satisfied clauses with a fixed multiple of $m$: the value $3m+\mathrm{val}(\Phi,\sigma)$ lies between $0.977\cdot\mathrm{OPT}(\Xi(\Phi))$ and $\mathrm{OPT}(\Xi(\Phi))$.
-- source:
--   Vega, A Distinct-Variable MAX-XOROR Gadget and a Conditional P = NP Consequence, https://github.com/frankvegadelgado/pnp/tree/p-versus-np (doc/paper.tex); Brakensiek, Huang, Potechin, Zwick, SIAM J. Discrete Math. 39(1), 2025

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_94.hex_59.Def_PNPMission_Complexity
import Definitions.hex_8c.hex_4c.Def_PNPMission_Instances
open PNP.Gadget PNP.Semantics
open PNPMission

theorem PNPMission.gap_test_in_P (y n : ℚ) (hn : 0 ≤ n) (hny : n < y) (hy : y ≤ 1)
    (hgap : n < 977 / 1000 * y) :
    ∃ D : Set (List Bool), InP D ∧
      ∀ (m : ℕ) (Φ : Fin m → Clause ℕ) (sg : Fin m → Fin 3 → Bool),
        0 < m → (∀ i, Distinct (Φ i)) →
          ((∀ O : ℕ, XiOpt Φ sg O → y * ((4 * m : ℕ) : ℚ) ≤ (O : ℚ)) →
              instanceBits (xiList Φ sg) ∈ D) ∧
          ((∀ O : ℕ, XiOpt Φ sg O → (O : ℚ) ≤ n * ((4 * m : ℕ) : ℚ)) →
              instanceBits (xiList Φ sg) ∉ D) := by sorry
