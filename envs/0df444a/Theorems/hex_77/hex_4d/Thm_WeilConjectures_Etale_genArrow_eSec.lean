-- Prove2me | Theorems.hex_77.hex_4d.Thm_WeilConjectures_Etale_genArrow_eSec
-- name    : WeilConjectures.Etale.genArrow_eSec
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:00:00.29699+00:00
-- url     : https://prove2.me/theorems/774da7ef-d6ac-52a4-88df-0d552cd36064
-- title:
--   Value of a generator map on the canonical section
-- statement:
--   For $f:Q\to R$ and $N$, `genArrow f N` sends the canonical section of $Q_!(\mathbb Z/N)$ to $f^*$ of the canonical section of $R_!(\mathbb Z/N)$.
--   For an étale $Q\to X$, $G(Q)=Q_!(\mathbb Z/N)$ (`genSheaf Q N`) has the canonical section `eSec Q N`; for $f:Q\to R$ over $X$, `genArrow f N` $:G(Q)\to G(R)$ is the map sending the canonical section of $Q$ to the restriction of that of $R$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 6.2.8, p. 266. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8b.hex_7f.Def_WeilConjectures_Etale_GenArrow
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek
import Definitions.hex_ea.hex_42.Def_WeilConjectures_Etale_SepClosed

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim
universe u
variable {X : Scheme.{u}}

theorem WeilConjectures.Etale.genArrow_eSec {Q R : X.Etale} (f : Q ⟶ R) (N : ℕ) :
    (genArrow f N).hom.app (op Q) (eSec Q N) = (genSheaf R N).obj.map f.op (eSec R N) := by sorry
