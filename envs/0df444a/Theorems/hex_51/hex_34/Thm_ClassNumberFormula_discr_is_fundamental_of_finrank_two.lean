-- Prove2me | Theorems.hex_51.hex_34.Thm_ClassNumberFormula_discr_is_fundamental_of_finrank_two
-- name    : ClassNumberFormula.discr_is_fundamental_of_finrank_two
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-28T10:46:49.618277+00:00
-- url     : https://prove2.me/theorems/5134aaa0-96aa-4941-8e87-0f4487d4c4de
-- title:
--   The discriminant of a quadratic number field is a fundamental discriminant
-- statement:
--   If $K/\mathbb Q$ is a quadratic extension, then the field discriminant $D_K$ is a fundamental discriminant: $D_K\neq 1$ and either $D_K\equiv 1\pmod 4$ is squarefree, or $D_K=4m$ with $m\equiv 2$ or $3\pmod 4$ squarefree.
--
--   This is the standard characterisation of discriminants of quadratic fields and licenses the Kronecker character packaging used in Dirichlet's class number formula.
--
--   **Formalization Note** Uses the platform definition `IsFundamentalDiscriminant`.
-- source:
--   Mission 'Class Number Formula' (cc969585); Davenport GTM74 Ch.6; Wikipedia Class number formula; hexagon:2611.01108v1; counterex d=4 for unstrengthened form

import Mathlib
import Definitions.hex_9b.hex_14.Def_ClassNumberFormula_Kronecker
open NumberField NumberField.InfinitePlace NumberField.Units Filter Topology Real

namespace ClassNumberFormula

theorem discr_is_fundamental_of_finrank_two (K : Type*) [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) :
    IsFundamentalDiscriminant (discr K) := by sorry

end ClassNumberFormula
