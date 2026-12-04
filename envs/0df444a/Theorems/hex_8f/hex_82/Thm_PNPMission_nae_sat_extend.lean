-- Prove2me | Theorems.hex_8f.hex_82.Thm_PNPMission_nae_sat_extend
-- name    : PNPMission.nae_sat_extend
-- status  : Proved
-- author  : @Frank Vega
-- created : 2026-12-03T11:51:23.547515+00:00
-- url     : https://prove2.me/theorems/8f822530-2f41-56df-b41b-cb64253b061e
-- title:
--   Composition from MAX NAE-3SAT to MAX-E3SAT (2): extension of an assignment
-- statement:
--   For every MAX NAE-3SAT instance $\Phi$ with $m$ clauses, every choice of signs, and every assignment $\sigma$ of the variables of $\Phi$, there is an assignment $\tau$ of $\Lambda(\Xi(\Phi))$ that agrees with $\sigma$ on the variables of $\Phi$ and satisfies exactly $7m+\mathrm{val}(\Phi,\sigma)$ clauses of $\Lambda(\Xi(\Phi))$.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/doc/paper.tex#L272, Lemma 14 (Composition from MAX NAE-3SAT to MAX-E3SAT), part (2); repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem PNPMission.nae_sat_extend {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) (σ : V → Bool) :
    ∃ τ : Target V m → Bool, restrict τ = σ ∧ naeSatVal Φ sg τ = 7 * m + naeVal Φ σ := by sorry
