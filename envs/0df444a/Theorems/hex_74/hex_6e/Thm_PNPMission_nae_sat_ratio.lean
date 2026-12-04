-- Prove2me | Theorems.hex_74.hex_6e.Thm_PNPMission_nae_sat_ratio
-- name    : PNPMission.nae_sat_ratio
-- status  : Proved
-- author  : @Frank Vega
-- created : 2026-12-03T11:51:23.348733+00:00
-- url     : https://prove2.me/theorems/746e73eb-ac64-59b1-a203-2e441d37bc56
-- title:
--   Ratio transfer from MAX-E3SAT to MAX NAE-3SAT
-- statement:
--   Let $\Phi$ be a MAX NAE-3SAT instance with $m$ clauses, $\rho$ a rational and $o$ a natural number (in the application, $o=\mathrm{OPT}(\Phi)$, so that $7m+o=\mathrm{OPT}_\vee(\Lambda(\Xi(\Phi)))$). If an assignment $\tau$ satisfies at least $\rho(7m+o)$ clauses of $\Lambda(\Xi(\Phi))$, then its restriction $\sigma$ to the variables of $\Phi$ satisfies at least $\rho(7m+o)-7m$ not-all-equal clauses of $\Phi$.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/doc/paper.tex#L293, Proposition 16 (Transfer of Approximation Ratios from MAX-E3SAT to MAX NAE-3SAT); repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem PNPMission.nae_sat_ratio {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool)
    {o : ℕ} (ρ : ℚ) (τ : Target V m → Bool)
    (h : ρ * ((7 * m + o : ℕ) : ℚ) ≤ (naeSatVal Φ sg τ : ℚ)) :
    ρ * ((7 * m + o : ℕ) : ℚ) - 7 * (m : ℚ) ≤ (naeVal Φ (restrict τ) : ℚ) := by sorry
