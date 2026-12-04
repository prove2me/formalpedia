-- Prove2me | Theorems.hex_98.hex_b7.Thm_PNPMission_xsat_value
-- name    : PNPMission.xsat_value
-- status  : Proved
-- author  : @Frank Vega
-- created : 2026-12-03T11:51:19.119233+00:00
-- url     : https://prove2.me/theorems/98b78816-cd09-5721-8cb4-0af6d5d6fabf
-- title:
--   Composition for MAX-XOROR (1): val(Λ(Θ), σ) = m + val(Θ, σ)
-- statement:
--   For every MAX-XOROR instance $\Theta$ with $m$ clauses and every assignment $\sigma$, the number of clauses of $\Lambda(\Theta)$ satisfied by $\sigma$ is $m+\mathrm{val}(\Theta,\sigma)$.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/doc/paper.tex#L232, Lemma 11 (Composition for MAX-XOROR), part (1); repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem PNPMission.xsat_value {V : Type*} {m : ℕ} (Ψ : Fin m → Clause V) (σ : V → Bool) :
    xsatVal Ψ σ = m + xorVal Ψ σ := by sorry
