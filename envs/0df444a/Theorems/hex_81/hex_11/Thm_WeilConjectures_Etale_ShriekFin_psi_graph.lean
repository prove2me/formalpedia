-- Prove2me | Theorems.hex_81.hex_11.Thm_WeilConjectures_Etale_ShriekFin_psi_graph
-- name    : WeilConjectures.Etale.ShriekFin.psi_graph
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:21:33.545868+00:00
-- url     : https://prove2.me/theorems/811179f2-3dc3-5def-a94d-8039a3166a98
-- title:
--   The unit for a finite étale map restricts to the identity along the graph
-- statement:
--   For $\pi:Y\to X$ finite étale (universe $0$), an abelian sheaf $F$ on $Y_{ét}$, an étale $V$ and $a\in F(V)$: restricting $\psi_F(a)$ along the graph $V\to V\times_XY$ gives back $a$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_3e.hex_d9.Def_WeilConjectures_Etale_FinPointRadHeavy
import Definitions.hex_7a.hex_5b.Def_WeilConjectures_Etale_FiniteSplitResidueFieldsPolynomial
import Definitions.hex_08.hex_0b.Def_WeilConjectures_Etale_ShriekFiniteEtaleHeavy1
import Mathlib

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.ShriekFin
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
variable {X Y : Scheme.{0}} (π : Y ⟶ X) [Etale π] [IsFinite π]

theorem WeilConjectures.Etale.ShriekFin.psi_graph (F : SmallEtaleAbelianSheaf Y) (V : Y.Etale) (a : ToType (F.obj.obj (op V))) :
    F.obj.map (graph π V).op (((WeilConjectures.Etale.ShriekFin.psi π).app F).hom.app (op V) a) = a := by sorry
