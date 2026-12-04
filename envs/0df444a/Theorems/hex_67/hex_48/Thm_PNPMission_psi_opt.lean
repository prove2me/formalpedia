-- Prove2me | Theorems.hex_67.hex_48.Thm_PNPMission_psi_opt
-- name    : PNPMission.psi_opt
-- status  : Proved
-- author  : @Frank Vega
-- created : 2026-12-03T11:51:19.60428+00:00
-- url     : https://prove2.me/theorems/67489454-1f19-557f-a321-13459d0b2a25
-- title:
--   Composition for 3SAT (3): OPT(Ψ(Φ)) = 2m + OPT(Φ)
-- statement:
--   If $o$ is the maximum number of clauses of the 3SAT instance $\Phi$ (with $m$ clauses) satisfied by one assignment, then $2m+o$ is the maximum number of clauses of $\Psi(\Phi)$ satisfied by one assignment, for every choice of signs of the fresh literals: $\mathrm{OPT}(\Psi(\Phi))=2m+\mathrm{OPT}_\vee(\Phi)$.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/doc/paper.tex#L201, Lemma 9 (Composition for 3SAT), part (3); repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem PNPMission.psi_opt {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) {o : ℕ} (ho : SatOpt Φ o) :
    PsiOpt Φ sg (2 * m + o) := by sorry
