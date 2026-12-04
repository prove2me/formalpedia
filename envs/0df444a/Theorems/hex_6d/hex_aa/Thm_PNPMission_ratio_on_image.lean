-- Prove2me | Theorems.hex_6d.hex_aa.Thm_PNPMission_ratio_on_image
-- name    : PNPMission.ratio_on_image
-- status  : Proved
-- author  : @Frank Vega
-- created : 2026-11-30T21:28:11.841135+00:00
-- url     : https://prove2.me/theorems/6daaa32b-9d0f-5761-b096-bab09e0c5cd2
-- title:
--   Approximation ratio 0.977 on the gadget family F
-- statement:
--   Let $\Phi$ be a MAX NAE-3SAT instance with $m$ clauses, with optimum $o$, and let $O$ be the optimum of $\Xi(\Phi)$. If an assignment $\sigma$ of $\Phi$ satisfies at least $\rho\,o$ clauses for some rational $\rho\ge0.908$, then $\sigma$ extends to an assignment $\tau$ of $\Xi(\Phi)$ that satisfies at least $0.977\,O$ clauses. (The polynomial running time is not part of this statement.)
-- source:
--   https://github.com/frankvegadelgado/pnp/blob/p-versus-np/doc/paper.tex#L121, Proposition 5 (Approximation Ratio 0.977 on F); repository https://github.com/frankvegadelgado/pnp, branch p-versus-np

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
open PNP.Gadget PNP.Semantics

theorem PNPMission.ratio_on_image {V : Type*} {m : ℕ} (Φ : Fin m → Clause V)
    (sg : Fin m → Fin 3 → Bool) (ρ : ℚ) (hρ : 908 / 1000 ≤ ρ) (σ : V → Bool) (o O : ℕ)
    (ho : NaeOpt Φ o) (hO : XiOpt Φ sg O) (hσ : ρ * (o : ℚ) ≤ (naeVal Φ σ : ℚ)) :
    ∃ τ : Target V m → Bool, restrict τ = σ ∧
      (977 / 1000 : ℚ) * (O : ℚ) ≤ (xiVal Φ sg τ : ℚ) := by sorry
