-- Prove2me | Theorems.hex_4b.hex_85.Thm_P06_PositiveFreshClausesPreserveIPS
-- name    : P06_PositiveFreshClausesPreserveIPS
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T19:39:41.312824+00:00
-- url     : https://prove2.me/theorems/4b85b919-4ce3-5cdf-9997-4377722cd36f
-- title:
--   Fresh-covered positive clauses preserve IPS existence and minimum degree
-- statement:
--   Over F₂, let an arbitrary original polynomial system be extended by any finite list of positive CNF clauses, each containing at least one fresh variable, represented by the ordinary clause-falsity polynomial. Setting every fresh variable to one makes each added source polynomial vanish identically. Consequently unrestricted ordinary IPS certificates exist for the original system exactly when they exist for the extended system; whenever certificates exist, their minimum total degrees are equal. The result allows arbitrary original polynomial sources and nonlinear placeholder dependence; it asserts no arithmetic-circuit size bound.
-- source:
--   Prove direct clause-polynomial restriction and apply the public general inert-source IPS degree theorem.

import Definitions.hex_49.hex_71.Def_P06_PositiveFreshIPSModel

theorem P06_PositiveFreshClausesPreserveIPS {Old Fresh I : Type*}
    (old : I → InertIPS.Poly Old) (clauses : List (List (Sum Old Fresh)))
    (hc : PositivePaddingIPS.FreshCovered clauses) :
    let added : Fin clauses.length → InertIPS.Poly (Sum Old Fresh) :=
      fun i => PositivePaddingIPS.clausePoly (clauses.get i)
    ((∃ C : InertIPS.Poly (Sum Old I), InertIPS.semanticCert old C) ↔
      ∃ C : InertIPS.Poly (Sum (Sum Old Fresh) (Sum I (Fin clauses.length))),
        InertIPS.semanticCert (InertIPS.extendedSources old added) C) ∧
    ∀ (hold : ∃ C : InertIPS.Poly (Sum Old I), InertIPS.semanticCert old C)
      (hnew : ∃ C : InertIPS.Poly (Sum (Sum Old Fresh) (Sum I (Fin clauses.length))),
        InertIPS.semanticCert (InertIPS.extendedSources old added) C),
      InertIPS.minimumSemanticDegree old hold =
        InertIPS.minimumSemanticDegree (InertIPS.extendedSources old added) hnew := by sorry
