-- Prove2me | Theorems.hex_82.hex_7a.Thm_WeilConjectures_TraceFormula_Proj_isTorsionSheaf_higherDirectImage
-- name    : WeilConjectures.TraceFormula.Proj.isTorsionSheaf_higherDirectImage
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:49:21.537271+00:00
-- url     : https://prove2.me/theorems/827a0d37-e802-5f27-9a50-a0a67f684799
-- title:
--   Higher direct images of torsion sheaves are torsion
-- statement:
--   For $f:X\to Y$ quasi-compact and quasi-separated and a torsion sheaf $F$, every $R^qf_*F$ is a torsion sheaf.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2a.hex_ae.Def_WeilConjectures_Etale_HenselianGlobalSections
import Definitions.hex_bb.hex_12.Def_WeilConjectures_Etale_HigherDirectImageComplement

open WeilConjectures
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u
variable {X Y : Scheme.{u}} [CompactSpace Y] [QuasiSeparatedSpace Y] (f : Y ⟶ X) [QuasiCompact f]
  [QuasiSeparated f]

theorem WeilConjectures.TraceFormula.Proj.isTorsionSheaf_higherDirectImage (q : ℕ) {F : SmallEtaleAbelianSheaf Y}
    (hF : HenselPair.IsTorsionSheaf F) :
    HenselPair.IsTorsionSheaf ((higherDirectImage f q).obj F) := by sorry
