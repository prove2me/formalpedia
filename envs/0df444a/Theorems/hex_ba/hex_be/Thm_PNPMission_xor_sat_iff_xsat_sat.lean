-- Prove2me | Theorems.hex_ba.hex_be.Thm_PNPMission_xor_sat_iff_xsat_sat
-- name    : PNPMission.xor_sat_iff_xsat_sat
-- status  : Proved
-- author  : @Frank Vega
-- created : 2026-12-03T11:51:19.064657+00:00
-- url     : https://prove2.me/theorems/babe3023-7030-5c32-9228-5cd12fa3ca92
-- title:
--   Composition for MAX-XOROR (3): Θ is satisfiable iff Λ(Θ) is
-- statement:
--   All $m$ clauses of a MAX-XOROR instance $\Theta$ are simultaneously satisfiable if and only if all $2m$ clauses of $\Lambda(\Theta)$ are.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/doc/paper.tex#L232, Lemma 11 (Composition for MAX-XOROR), part (3); repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem PNPMission.xor_sat_iff_xsat_sat {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) :
    (∃ σ : V → Bool, xorVal Ψ σ = m) ↔ ∃ σ : V → Bool, xsatVal Ψ σ = 2 * m := by sorry
