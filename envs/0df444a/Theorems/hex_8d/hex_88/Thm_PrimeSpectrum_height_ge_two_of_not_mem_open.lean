-- Prove2me | Theorems.hex_8d.hex_88.Thm_PrimeSpectrum_height_ge_two_of_not_mem_open
-- name    : PrimeSpectrum.height_ge_two_of_not_mem_open
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:28.327365+00:00
-- url     : https://prove2.me/theorems/8d889401-e252-5d07-b4a1-6fedd9e5815b
-- title:
--   Points outside an open with complement of codimension two have height two
-- statement:
--   If $V\subseteq\operatorname{Spec}A$ is open with complement of codimension $\ge2$ (Lean `ComplementCodimAtLeastTwo`) and $\mathfrak p\notin V$, then $\operatorname{ht}\mathfrak p\ge2$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_83.hex_e6.Def_PrimeSpectrum_CodimensionTwoOpenComplement

set_option autoImplicit false
universe u

theorem PrimeSpectrum.height_ge_two_of_not_mem_open
    {A : Type u} [hA : CommRing A]
    (V : TopologicalSpace.Opens (PrimeSpectrum A))
    (hV : PrimeSpectrum.ComplementCodimAtLeastTwo V)
    (p : PrimeSpectrum A) (hp : p ∉ V) :
    2 ≤ p.asIdeal.height := by sorry
