-- Prove2me | Theorems.hex_b8.hex_57.Thm_PNPMission_sat_iff_psi_sat
-- name    : PNPMission.sat_iff_psi_sat
-- status  : Proved
-- author  : @Frank Vega
-- created : 2026-12-03T11:51:22.522135+00:00
-- url     : https://prove2.me/theorems/b857a22a-dd06-5d5b-904d-38dc78be5481
-- title:
--   Composition for 3SAT (4): Φ is satisfiable iff all 3m clauses of Ψ(Φ) are
-- statement:
--   A 3SAT instance $\Phi$ with $m$ clauses is satisfiable if and only if some assignment satisfies all $3m$ clauses of the MAX-XOROR instance $\Psi(\Phi)$, for every choice of signs of the fresh literals. Hence $\Phi\mapsto\Psi(\Phi)$ is a polynomial-time reduction from 3SAT to deciding whether all clauses of a MAX-XOROR instance can be satisfied simultaneously.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/doc/paper.tex#L201, Lemma 9 (Composition for 3SAT), part (4); repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem PNPMission.sat_iff_psi_sat {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) :
    (∃ σ : V → Bool, satVal Φ σ = m) ↔ ∃ τ : Target V m → Bool, psiVal Φ sg τ = 3 * m := by sorry
