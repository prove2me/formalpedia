-- Prove2me | Theorems.hex_4e.hex_f2.Thm_PNPMission_nae_sat_upper
-- name    : PNPMission.nae_sat_upper
-- status  : Proved
-- author  : @Frank Vega
-- created : 2026-12-03T11:51:23.548671+00:00
-- url     : https://prove2.me/theorems/4ef2d7e7-e66b-5617-bf9e-8ffdc2245bfb
-- title:
--   Composition from MAX NAE-3SAT to MAX-E3SAT (1): val(Λ(Ξ(Φ)), τ) ≤ 7m + val(Φ, σ)
-- statement:
--   For every MAX NAE-3SAT instance $\Phi$ with $m$ clauses, every choice of signs, and every assignment $\tau$ of $\Lambda(\Xi(\Phi))$ with restriction $\sigma$ to the variables of $\Phi$, the number of satisfied clauses of $\Lambda(\Xi(\Phi))$ is at most $7m+\mathrm{val}(\Phi,\sigma)$, where $\mathrm{val}(\Phi,\sigma)$ is the number of not-all-equal clauses of $\Phi$ satisfied by $\sigma$.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/doc/paper.tex#L272, Lemma 14 (Composition from MAX NAE-3SAT to MAX-E3SAT), part (1), inequality; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem PNPMission.nae_sat_upper {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) (τ : Target V m → Bool) :
    naeSatVal Φ sg τ ≤ 7 * m + naeVal Φ (restrict τ) := by sorry
