-- Prove2me | Theorems.hex_59.hex_d9.Thm_WeilConjectures_P1Proper_TorsorClass_compat_y
-- name    : WeilConjectures.P1Proper.TorsorClass.compat_y
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T15:32:22.042228+00:00
-- url     : https://prove2.me/theorems/59d9b154-6702-543f-8325-e2f28266b652
-- title:
--   Compatibility of the local realizations on overlaps
-- statement:
--   Let $0\to S_1\to S_2\to S_3\to0$ be a short exact sequence of abelian sheaves on $X_{\text{ét}}$, $e:S_1\cong\underline M$ (the locally constant sheaf, Lean `LCM X M`), $U$ an object of $X_{\text{ét}}$, $s\in S_3(U)$ and $P$ a finite étale $M$-torsor over $U$. A realization of $P$ over $s$ (Lean `Real S e s P`) is a section $y\in S_2(E)$, $E=P\to U\to X$, mapping to $s|_E$ with $\mathrm{act}_m^*y=y+m$ for all $m\in M$. In the gluing of the torsors `PV V` over affine opens, two maps $a,b$ from an object $Y$ of $X_{\text{ét}}$ to the local torsor objects over $V$ and $V'$ with the same composite to the glued torsor pull back the local sections $y_V$ and $y_{V'}$ to the same section of $S_2(Y)$.
-- source:
--   Stacks Project, chapter Constructions of Schemes (chapter PDF compiled 2026-07-14), Lemma 2.1 (tag 01LH), relative glueing, p. 2. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_ca.hex_7e.Def_WeilConjectures_P1Proper_TorsorClassGlueHeavy1
import Definitions.hex_22.hex_15.Def_WeilConjectures_P1Proper_TorsorClassRealHeavy
import Mathlib

open WeilConjectures WeilConjectures.P1Proper
open WeilConjectures.P1Proper.TorsorClass
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian FiniteFields.Etale
open Torsor0A5G WeilConjectures.Etale WeilConjectures.Etale.Torsor WeilConjectures.Etale.LocConstU
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u
variable {X : Scheme.{u}} {M : Ab.{u + 1}}
variable [Finite M] {S : ShortComplex (SmallEtaleAbelianSheaf X)} (hS : S.ShortExact)
  [Injective S.X₂] (e : S.X₁ ≅ LCM X M) (s : ToType (S.X₃.obj.obj (op (topEtale X))))

theorem WeilConjectures.P1Proper.TorsorClass.compat_y (V V' : X.affineOpens) (Y : X.Etale) (a : Y ⟶ Eobj (UV V) (PV hS e s V))
    (b : Y ⟶ Eobj (UV V') (PV hS e s V')) (hab : a ≫ jV hS e s V = b ≫ jV hS e s V') :
    S.X₂.obj.map a.op (RV hS e s V).y = S.X₂.obj.map b.op (RV hS e s V').y := by sorry
