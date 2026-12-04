-- Prove2me | Theorems.hex_66.hex_5e.Thm_PNPMission_sat_gadget_value
-- name    : PNPMission.sat_gadget_value
-- status  : Proved
-- author  : @Frank Vega
-- created : 2026-12-03T11:51:22.04184+00:00
-- url     : https://prove2.me/theorems/665e1a49-1a90-5287-8ac0-14c6bfca38c7
-- title:
--   Gadget valuation for 3SAT: the three MAX-XOROR clauses are worth 2 or 3
-- statement:
--   Let $x,y,z$ be the truth values of the three literals of a 3SAT clause $C=x\vee y\vee z$ and $s_a,s_b$ arbitrary signs of two fresh literals. With $a'=a\oplus s_a$ and $b'=b\oplus s_b$, the gadget $\Psi_C$ consists of the three MAX-XOROR clauses $x\vee(\bar y\oplus a')$, $y\vee(a'\oplus b')$ and $z\vee(\bar y\oplus b')$. For every choice of the fresh variables $a,b$, the number of satisfied clauses is at most $3$ when $C$ is satisfied and at most $2$ otherwise, and some choice of $a,b$ attains this value. Thus the maximum is $2+\mathbf{1}[C\text{ is satisfied}]$.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/doc/paper.tex#L173, Lemma 7 (Gadget Valuation for 3SAT); repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_65.hex_4d.Def_PNPMission_Reductions
open PNP.Gadget PNP.Semantics PNP.ThreeSat PNP.XororSat PNP.NaeSat

theorem PNPMission.sat_gadget_value : ∀ x y z sa sb : Bool,
    (∀ a b : Bool,
      (x || ((!y) ^^ (a ^^ sa))).toNat + (y || ((a ^^ sa) ^^ (b ^^ sb))).toNat +
        (z || ((!y) ^^ (b ^^ sb))).toNat ≤ (if (x || y || z) = true then 3 else 2)) ∧
    ∃ a b : Bool,
      (x || ((!y) ^^ (a ^^ sa))).toNat + (y || ((a ^^ sa) ^^ (b ^^ sb))).toNat +
        (z || ((!y) ^^ (b ^^ sb))).toNat = (if (x || y || z) = true then 3 else 2) := by sorry
