-- Prove2me | Theorems.hex_a3.hex_00.Thm_PNPMission_xsat_gadget_value
-- name    : PNPMission.xsat_gadget_value
-- status  : Proved
-- author  : @Frank Vega
-- created : 2026-12-03T11:51:23.2029+00:00
-- url     : https://prove2.me/theorems/a3006770-f73b-57c8-aca0-eb8a12698ec2
-- title:
--   Gadget valuation for MAX-XOROR: the pair x∨y∨z, x∨¬y∨¬z is worth 1 + [x ∨ (y ⊕ z)]
-- statement:
--   For all truth values $x,y,z$ of three literals, the number of satisfied clauses among the two 3SAT clauses $x\vee y\vee z$ and $x\vee\bar y\vee\bar z$ equals $1+\mathbf{1}[x\vee(y\oplus z)]$.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/doc/paper.tex#L224, Lemma 10 (Gadget Valuation for MAX-XOROR); repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem PNPMission.xsat_gadget_value : ∀ x y z : Bool,
    (x || y || z).toNat + (x || !y || !z).toNat = 1 + (x || (y ^^ z)).toNat := by sorry
