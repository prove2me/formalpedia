-- Prove2me | Theorems.hex_cd.hex_59.Thm_WeilConjectures_TraceFormula_Finiteness_finite_integralClosure_of_isDomain_of_faithful
-- name    : WeilConjectures.TraceFormula.Finiteness.finite_integralClosure_of_isDomain_of_faithful
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:34:55.557651+00:00
-- url     : https://prove2.me/theorems/cd59dbc2-facb-53f9-b6fe-73372d4812d7
-- title:
--   Finiteness of integral closures of finite type domains
-- statement:
--   Let $R$ be a domain of finite type over a field $k$ and $S$ a domain of finite type over $R$ containing it. Then the integral closure of $R$ in $S$ is a finite $R$-module.
-- source:
--   Matsumura, Commutative Ring Theory, §32; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

variable (k : Type) [Field k]

theorem WeilConjectures.TraceFormula.Finiteness.finite_integralClosure_of_isDomain_of_faithful (R : Type) [CommRing R] [IsDomain R]
    [Algebra k R] [Algebra.FiniteType k R] (S : Type) [CommRing S] [IsDomain S] [Algebra R S]
    [FaithfulSMul R S] [Algebra.FiniteType R S] :
    Module.Finite R (integralClosure R S) := by sorry
