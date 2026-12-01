-- Prove2me | Theorems.hex_d3.hex_98.Thm_PNPMission_xiVal_le
-- name    : PNPMission.xiVal_le
-- status  : Proved
-- author  : @Frank Vega
-- created : 2026-11-30T21:27:39.37343+00:00
-- url     : https://prove2.me/theorems/d398e963-cec5-5e41-b3b9-da7b46e6dadc
-- title:
--   Composition lemma (1): $\mathrm{val}(\Xi(\Phi),\tau)\le 3m+\mathrm{val}(\Phi,\sigma)$
-- statement:
--   For a MAX NAE-3SAT instance $\Phi$ with $m$ clauses, arbitrary signs of the fresh literals and every assignment $\tau$ of $\Xi(\Phi)$ with restriction $\sigma$ to the variables of $\Phi$, the number of clauses of $\Xi(\Phi)$ satisfied by $\tau$ is at most $3m+\mathrm{val}(\Phi,\sigma)$.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/doc/paper.tex#L102, Lemma 4 (Composition), part (1); repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
open PNP.Gadget PNP.Semantics

theorem PNPMission.xiVal_le {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) (τ : Target V m → Bool) :
    xiVal Φ sg τ ≤ 3 * m + naeVal Φ (restrict τ) := by sorry
