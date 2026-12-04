-- Prove2me | Theorems.hex_c7.hex_67.Thm_PNPMission_nae_sat_ratio_sat
-- name    : PNPMission.nae_sat_ratio_sat
-- status  : Proved
-- author  : @Frank Vega
-- created : 2026-12-03T11:51:19.431696+00:00
-- url     : https://prove2.me/theorems/c767ed87-935c-50c1-bf2c-78f709f24b7a
-- title:
--   Ratio transfer from MAX-E3SAT to satisfiable MAX NAE-3SAT: ρ gives 8ρ − 7
-- statement:
--   Let $\Phi$ be a MAX NAE-3SAT instance with $m$ clauses and $\rho$ a rational. If an assignment $\tau$ satisfies at least $\rho\cdot 8m$ clauses of $\Lambda(\Xi(\Phi))$, then its restriction to the variables of $\Phi$ satisfies at least $(8\rho-7)m$ clauses of $\Phi$. When all clauses of $\Phi$ are simultaneously satisfiable, $8m=\mathrm{OPT}_\vee(\Lambda(\Xi(\Phi)))$ and $m=\mathrm{OPT}(\Phi)$, so a ratio $\rho$ for MAX-E3SAT on $\Lambda(\Xi(\Phi))$ gives the ratio $8\rho-7$ for $\Phi$.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/doc/paper.tex#L293, Proposition 16 (Transfer of Approximation Ratios from MAX-E3SAT to MAX NAE-3SAT); repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem PNPMission.nae_sat_ratio_sat {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool)
    (ρ : ℚ) (τ : Target V m → Bool)
    (h : ρ * ((8 * m : ℕ) : ℚ) ≤ (naeSatVal Φ sg τ : ℚ)) :
    (8 * ρ - 7) * (m : ℚ) ≤ (naeVal Φ (restrict τ) : ℚ) := by sorry
