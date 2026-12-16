-- Prove2me | Theorems.hex_8a.hex_18.Thm_P06BooleanVanishingOptimalDegree
-- name    : P06BooleanVanishingOptimalDegree
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-16T05:27:26.348438+00:00
-- url     : https://prove2.me/theorems/8a18a231-cf8e-59a3-9069-3fcacf042ee9
-- title:
--   Optimal total degree of Boolean-vanishing polynomial certificates
-- statement:
--   For every nonzero polynomial p over F₂ that vanishes at every Boolean point, there is a certificate S in the polynomial ring with variables (xᵢ,zᵢ) such that setting z=0 gives zero and setting zᵢ=xᵢ²+xᵢ gives p. The least possible totalDegree of such an S, measured in the combined source variables before substitution, equals the maximum over exponent vectors in p.support of the sum over i of ceil(eᵢ/2).
-- source:
--   P06-04 mathematical statement supplied for formalization; no novelty claim is made.

import Definitions.hex_13.hex_d3.Def_P06BooleanLift
open Definitions.Def_P06BooleanLift

theorem P06BooleanVanishingOptimalDegree {n : ℕ} (p : Poly (Vars n)) : p ≠ 0 → (∀ a : Vars n → K, MvPolynomial.aeval a p = 0) → (∃ S : Poly (SourceVars n), IsCertificate p S ∧ S.totalDegree = BooleanDegree p) ∧ (∀ S : Poly (SourceVars n), IsCertificate p S → BooleanDegree p ≤ S.totalDegree) := by sorry
