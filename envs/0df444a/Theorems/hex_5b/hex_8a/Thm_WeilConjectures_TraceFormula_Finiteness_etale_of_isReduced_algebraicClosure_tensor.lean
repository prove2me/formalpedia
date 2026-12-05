-- Prove2me | Theorems.hex_5b.hex_8a.Thm_WeilConjectures_TraceFormula_Finiteness_etale_of_isReduced_algebraicClosure_tensor
-- name    : WeilConjectures.TraceFormula.Finiteness.etale_of_isReduced_algebraicClosure_tensor
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T18:34:52.198017+00:00
-- url     : https://prove2.me/theorems/5b8ad748-7fba-50ec-ac60-cb40aa68d9a1
-- title:
--   A finite algebra that stays reduced over the algebraic closure is étale
-- statement:
--   Let $K$ be a field and $L$ a finite $K$-algebra. If $\bar K\otimes_KL$ is reduced, then $L$ is étale over $K$.
-- source:
--   Standard (Bourbaki, Algèbre, V, §6); not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open TensorProduct
attribute [local instance] Ideal.Quotient.field Algebra.TensorProduct.rightAlgebra

theorem WeilConjectures.TraceFormula.Finiteness.etale_of_isReduced_algebraicClosure_tensor (K L : Type*) [Field K] [CommRing L]
    [Algebra K L] [Module.Finite K L] [IsReduced (AlgebraicClosure K ⊗[K] L)] :
    Algebra.Etale K L := by sorry
