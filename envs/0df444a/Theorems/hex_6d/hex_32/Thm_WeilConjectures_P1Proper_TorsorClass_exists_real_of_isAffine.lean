-- Prove2me | Theorems.hex_6d.hex_32.Thm_WeilConjectures_P1Proper_TorsorClass_exists_real_of_isAffine
-- name    : WeilConjectures.P1Proper.TorsorClass.exists_real_of_isAffine
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:21:11.768308+00:00
-- url     : https://prove2.me/theorems/6d32b3fe-8bf0-5cfc-8122-61df6857e631
-- title:
--   Every section is realized over an affine object of the étale site
-- statement:
--   Let $0\to S_1\to S_2\to S_3\to0$ be a short exact sequence of abelian sheaves on $X_{\text{ét}}$, $e:S_1\cong\underline M$ (the locally constant sheaf, Lean `LCM X M`), $U$ an object of $X_{\text{ét}}$, $s\in S_3(U)$ and $P$ a finite étale $M$-torsor over $U$. A realization of $P$ over $s$ (Lean `Real S e s P`) is a section $y\in S_2(E)$, $E=P\to U\to X$, mapping to $s|_E$ with $\mathrm{act}_m^*y=y+m$ for all $m\in M$. Let $U$ be an object of $X_{\text{ét}}$ with affine total space, $M$ finite, $S$ exact with $S_2$ injective, $e:S_1\cong\underline M$ and $s\in S_3(U)$. There is a finite étale $M$-torsor $P$ over $U$ with a realization over $s$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 36.2 (tag 03Q1), p. 48. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_12.hex_cf.Def_WeilConjectures_P1Proper_TorsorClassReal

open WeilConjectures WeilConjectures.P1Proper
open WeilConjectures.P1Proper.TorsorClass
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian FiniteFields.Etale
open Torsor0A5G WeilConjectures.Etale WeilConjectures.Etale.Torsor WeilConjectures.Etale.LocConstU
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u
variable {X : Scheme.{u}} {M : Ab.{u + 1}} {Z : Scheme.{u}} (j : Z ⟶ X) [AlgebraicGeometry.Etale j]
variable [Finite M]

theorem WeilConjectures.P1Proper.TorsorClass.exists_real_of_isAffine (U : X.Etale) [IsAffine U.left]
    {S : ShortComplex (SmallEtaleAbelianSheaf X)} (hS : S.ShortExact) [Injective S.X₂]
    (e : S.X₁ ≅ LCM X M) (s : ToType (S.X₃.obj.obj (op U))) :
    ∃ P : FEtTorsor U.left M, Nonempty (Real S e s P) := by sorry
