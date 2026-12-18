-- Prove2me | Theorems.hex_86.hex_58.Thm_StochGameMemory_discValue_continuousOn
-- name    : StochGameMemory.discValue_continuousOn
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:22:46.734314+00:00
-- url     : https://prove2.me/theorems/8658fb55-686b-540d-92dd-17b3c0ad28c4
-- title:
--   $\lambda\mapsto v_\lambda(z)$ is continuous on $(0,1]$
-- statement:
--   Let $\Gamma$ be a finite stochastic game with nonempty state and action sets and let $z$ be a state. The discounted value
--   $$\lambda\longmapsto v_\lambda(z)$$
--   is continuous on the interval $(0,1]$.
--
--   This regularity is one of the ingredients of the asymptotic analysis of $v_\lambda$ as $\lambda\to0^+$.
-- source:
--   Hansen, Ibsen-Jensen, Neyman, Stochastic Games with Limited Public Memory, arXiv:2505.02623v1, Section 4, p. 13 (PDF 14), properties of $\lambda\mapsto v_\lambda$

import Mathlib
import Definitions.hex_78.hex_10.Def_StochGameMemory_Game

namespace StochGameMemory

/-- The discounted value `λ ↦ v_λ(z)` is continuous on `(0, 1]`. -/
theorem discValue_continuousOn
    {Z I J : Type*} [Fintype Z] [Fintype I] [Fintype J] [Nonempty Z] [Nonempty I] [Nonempty J]
    (Γ : StochasticGame Z I J) (z : Z) :
    ContinuousOn (fun lam : ℝ => Γ.discValue lam z) (Set.Ioc 0 1) := by sorry

end StochGameMemory
