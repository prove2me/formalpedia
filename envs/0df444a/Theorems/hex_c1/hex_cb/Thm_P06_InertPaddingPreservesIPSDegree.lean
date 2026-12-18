-- Prove2me | Theorems.hex_c1.hex_cb.Thm_P06_InertPaddingPreservesIPSDegree
-- name    : P06_InertPaddingPreservesIPSDegree
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-18T09:41:08.526395+00:00
-- url     : https://prove2.me/theorems/c1cb933a-5051-52ef-ae07-c149eac0363b
-- title:
--   Inert fresh-variable padding preserves unrestricted IPS existence and minimum degree
-- statement:
--   Over F₂, retain every old source polynomial and add arbitrary new source polynomials in old and fresh variables. Suppose that each added source becomes the zero polynomial after every fresh variable is set to one. Ordinary IPS certificates exist for the extended system exactly when they exist for the old system; when they exist, the two minimum total degrees are equal. Total degree counts both input variables and source-slot variables, and source-slot dependence may be nonlinear. Index types need not be finite, although each polynomial has finite support. This is an algebraic padding lemma; it does not assert a formula-specific clause count or an arithmetic-circuit size bound.
-- source:
--   P06 research archive, exact-four occurrence padding and IPS preservation; standalone algebraic lemma; no originality claim.

import Definitions.hex_20.hex_e4.Def_P06_InertPaddingModel

theorem P06_InertPaddingPreservesIPSDegree {Old Fresh I J : Type*}
    (old : I → InertIPS.Poly Old)
    (added : J → InertIPS.Poly (Sum Old Fresh))
    (hadded : ∀ j, InertIPS.freshOne (added j) = 0) :
    ((∃ C : InertIPS.Poly (Sum Old I), InertIPS.semanticCert old C) ↔
      ∃ C : InertIPS.Poly (Sum (Sum Old Fresh) (Sum I J)),
        InertIPS.semanticCert (InertIPS.extendedSources old added) C) ∧
    ∀ (hold : ∃ C : InertIPS.Poly (Sum Old I), InertIPS.semanticCert old C)
      (hnew : ∃ C : InertIPS.Poly (Sum (Sum Old Fresh) (Sum I J)),
        InertIPS.semanticCert (InertIPS.extendedSources old added) C),
      InertIPS.minimumSemanticDegree old hold =
        InertIPS.minimumSemanticDegree (InertIPS.extendedSources old added) hnew := by sorry
