-- Prove2me | Theorems.hex_b6.hex_97.Thm_PNPMission_distinct_polarity_free
-- name    : PNPMission.distinct_polarity_free
-- status  : Proved
-- author  : @Frank Vega
-- created : 2026-11-30T21:27:28.4413+00:00
-- url     : https://prove2.me/theorems/b697248a-cf0a-50c2-aa93-fe83723ff417
-- title:
--   Being on three distinct variables does not depend on the signs
-- statement:
--   For variables $x,y,z$ and any two sign patterns $(s_1,s_2,s_3)$ and $(t_1,t_2,t_3)$, the clause on the literals $(x,s_1),(y,s_2),(z,s_3)$ is on three distinct variables if and only if the clause on $(x,t_1),(y,t_2),(z,t_3)$ is. This is the free-literal-polarity precondition of Håstad's theorem checked in the paper.
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/doc/paper.tex#L142, Proposition 6 (Precondition Satisfaction and Quantitative Comparison with Håstad's 3/4 Threshold), free literal polarity; repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
open PNP.Gadget PNP.Semantics

theorem PNPMission.distinct_polarity_free {V : Type*} (x y z : V) (s₁ s₂ s₃ t₁ t₂ t₃ : Bool) :
    Distinct ((x, s₁), (y, s₂), (z, s₃)) ↔ Distinct ((x, t₁), (y, t₂), (z, t₃)) := by sorry
