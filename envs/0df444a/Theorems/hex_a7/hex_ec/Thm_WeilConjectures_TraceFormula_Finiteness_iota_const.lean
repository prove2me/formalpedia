-- Prove2me | Theorems.hex_a7.hex_ec.Thm_WeilConjectures_TraceFormula_Finiteness_iota_const
-- name    : WeilConjectures.TraceFormula.Finiteness.iota_const
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:22:00.004798+00:00
-- url     : https://prove2.me/theorems/a7ec0b52-4e5d-50cc-ba30-b5d31df16bbe
-- title:
--   The map from Z/ℓ on constant sections
-- statement:
--   For a global section $b$ of $N$ with $\ell b=0$, the morphism `iota E N ℓ b hb` sends the constant section $k$ over an étale $U$ to the restriction to $U$ of `gHom E N ℓ b hb k`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d6.hex_32.Def_WeilConjectures_TraceFormula_FinitenessCdFieldPGroupMain

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.GaloisCech WeilConjectures.Etale.LocConstU
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
variable (E M : Type) [Field E] [Field M] [Algebra E M] [FiniteDimensional E M] [IsGalois E M]
variable {A : Ab.{1}}
  {N : SmallEtaleAbelianSheaf (SpecK E)}
variable (N) (ℓ : ℕ) (b : ToType (N.obj.obj (op (etaleObj E E)))) (hb : ℓ • b = 0)

theorem WeilConjectures.TraceFormula.Finiteness.iota_const (U : (SpecK E).Etale) (k : ToType (ZN.{0} ℓ)) :
    (iota E N ℓ b hb).hom.app (op U) (LocallyConstant.const _ k) =
      N.obj.map ((etaleObjSelfIsTerminal E).from U).op (gHom E N ℓ b hb k) := by sorry
