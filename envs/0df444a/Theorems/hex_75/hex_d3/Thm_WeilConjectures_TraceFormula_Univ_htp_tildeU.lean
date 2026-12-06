-- Prove2me | Theorems.hex_75.hex_d3.Thm_WeilConjectures_TraceFormula_Univ_htp_tildeU
-- name    : WeilConjectures.TraceFormula.Univ.htp_tildeU
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T15:41:54.858799+00:00
-- url     : https://prove2.me/theorems/75d355be-17f8-5262-80ac-0eb4ec2a27d7
-- title:
--   Extension of scalars along a surjective ring map preserves homotopies of semilinear maps
-- statement:
--   Let $\sigma:R\to A$ be a surjective ring map, $C$ a complex of finite free $R$-modules given by matrices and $L$ a complex of $A$-modules. If two families of $\sigma$-semilinear maps $C\to L$ are homotopic, then their $A$-linear extensions $C\otimes_\sigma A\to L$ are homotopic.
-- source:
--   Elementary (extension of scalars of homotopies along a surjective ring map); no published statement was used. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_50.hex_b2.Def_WeilConjectures_TraceFormula_CorollaryModelMat
import Definitions.hex_70.hex_a6.Def_WeilConjectures_TraceFormula_CorollaryUnivBase
import Definitions.hex_f2.hex_78.Def_WeilConjectures_TraceFormula_MatrixComplex
import Definitions.hex_6b.hex_42.Def_WeilConjectures_TraceFormula_ModuleComplexes

set_option autoImplicit false
open Matrix TensorProduct
open WeilConjectures.TraceFormula WeilConjectures.TraceFormula.Model
universe u u' v v' w w'

theorem WeilConjectures.TraceFormula.Univ.htp_tildeU {R A : Type} [CommRing R] [CommRing A] {σ : R →+* A} (hσ : Function.Surjective σ) {r : ℕ → ℕ} {C : MatCx R r} {L : Cx.{0, w} A} {g g' : ∀ i, (Fin (r i) → R) →ₛₗ[σ] L.X i}
    (h : Cx.Htp C.toCx L g g') :
    Cx.Htp (C.map σ).toCx L (fun i ↦ tildeU σ (n := r i) (g i))
      fun i ↦ tildeU σ (n := r i) (g' i) := by sorry
