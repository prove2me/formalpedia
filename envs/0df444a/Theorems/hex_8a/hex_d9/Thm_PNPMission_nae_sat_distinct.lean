-- Prove2me | Theorems.hex_8a.hex_d9.Thm_PNPMission_nae_sat_distinct
-- name    : PNPMission.nae_sat_distinct
-- status  : Proved
-- author  : @Frank Vega
-- created : 2026-12-03T11:51:19.059362+00:00
-- url     : https://prove2.me/theorems/8ad90583-ed6b-5af6-b791-82910252dc81
-- title:
--   Distinct variables of the composed image Λ(Ξ(Φ))
-- statement:
--   Let $\Phi$ be a MAX NAE-3SAT instance with $m$ clauses, each on three distinct variables, $\Xi(\Phi)$ its MAX-XOROR gadget image (four clauses per source clause, for any signs of the fresh literals), and $\Lambda(\Xi(\Phi))$ the 3SAT instance obtained by replacing each clause $x\vee(y\oplus z)$ of $\Xi(\Phi)$ with $x\vee y\vee z$ and $x\vee\bar y\vee\bar z$. Every one of the eight clauses replacing a clause of $\Phi$ is on three distinct variables, so $\Lambda(\Xi(\Phi))$ is an instance of MAX-E3SAT with $8m$ clauses.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/doc/paper.tex#L269, Section 7 (The Composed Reduction from MAX NAE-3SAT to MAX-E3SAT), distinct variables; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem PNPMission.nae_sat_distinct {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) (hΦ : ∀ i, Distinct (Φ i)) :
    ∀ i, ∀ cl ∈ naeSatBlock Φ sg i, Distinct cl := by sorry
