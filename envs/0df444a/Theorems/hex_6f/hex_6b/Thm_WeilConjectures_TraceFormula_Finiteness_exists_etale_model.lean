-- Prove2me | Theorems.hex_6f.hex_6b.Thm_WeilConjectures_TraceFormula_Finiteness_exists_etale_model
-- name    : WeilConjectures.TraceFormula.Finiteness.exists_etale_model
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:58.94187+00:00
-- url     : https://prove2.me/theorems/6f6b6e4d-4066-57a1-b49b-dbf8b85f174b
-- title:
--   An étale model of a finite separable extension over a Dedekind domain
-- statement:
--   Let $B$ be a Dedekind domain with fraction field $L$ and $L'/L$ finite separable. There is a domain $B''$, étale over $B$, with an embedding into $L'$ making $L'$ its fraction field.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option backward.isDefEq.respectTransparency false

theorem WeilConjectures.TraceFormula.Finiteness.exists_etale_model (B L L' : Type) [CommRing B] [IsDedekindDomain B] [Field L]
    [Algebra B L] [IsFractionRing B L] [Field L'] [Algebra L L'] [Algebra B L']
    [IsScalarTower B L L'] [FiniteDimensional L L'] [Algebra.IsSeparable L L'] :
    ∃ (B'' : Type) (_ : CommRing B'') (_ : IsDomain B'') (_ : Algebra B B'')
      (_ : Algebra.Etale B B'') (_ : Algebra B'' L') (_ : IsScalarTower B B'' L'),
      IsFractionRing B'' L' := by sorry
