-- Prove2me | Theorems.hex_ba.hex_99.Thm_PNPMission_nae_gadget_value
-- name    : PNPMission.nae_gadget_value
-- status  : Proved
-- author  : @Frank Vega
-- created : 2026-11-30T21:27:05.832844+00:00
-- url     : https://prove2.me/theorems/ba99b04a-ed86-5a75-a9a5-b1ab0ce740eb
-- title:
--   Gadget valuation: the four clauses are worth $3$ or $4$
-- statement:
--   Let $x,y,z$ be the truth values of the three literals of a MAX NAE-3SAT clause and $s_a,s_b,s_c$ arbitrary signs of the three fresh literals. For every choice of the three fresh variables $a,b,c$, the number of satisfied clauses among $a'\vee(x\oplus y)$, $b'\vee(y\oplus z)$, $c'\vee(z\oplus x)$, $\bar c'\vee(a'\oplus b')$ (with $a'=a\oplus s_a$, and similarly $b',c'$) is at most $3$ when $x=y=z$ and at most $4$ otherwise, and some choice of $a,b,c$ attains this value.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/doc/paper.tex#L72, Lemma 2 (Gadget Valuation); repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
open PNP.Gadget PNP.Semantics

theorem PNPMission.nae_gadget_value : ∀ x y z sa sb sc : Bool,
    (∀ a b c : Bool,
      ((a ^^ sa) || (x ^^ y)).toNat + ((b ^^ sb) || (y ^^ z)).toNat +
        ((c ^^ sc) || (z ^^ x)).toNat +
        ((!(c ^^ sc)) || ((a ^^ sa) ^^ (b ^^ sb))).toNat ≤ (if x = y ∧ y = z then 3 else 4)) ∧
    ∃ a b c : Bool,
      ((a ^^ sa) || (x ^^ y)).toNat + ((b ^^ sb) || (y ^^ z)).toNat +
        ((c ^^ sc) || (z ^^ x)).toNat +
        ((!(c ^^ sc)) || ((a ^^ sa) ^^ (b ^^ sb))).toNat = (if x = y ∧ y = z then 3 else 4) := by sorry
