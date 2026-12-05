-- Prove2me | Theorems.hex_b9.hex_da.Thm_WeilConjectures_P1Proper_TorsorClass_exists_real_affine
-- name    : WeilConjectures.P1Proper.TorsorClass.exists_real_affine
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:21:10.107346+00:00
-- url     : https://prove2.me/theorems/b9da017f-7055-555c-897f-32cf8c9e96d4
-- title:
--   Every section of the quotient is realized over an affine scheme
-- statement:
--   Let $0\to S_1\to S_2\to S_3\to0$ be a short exact sequence of abelian sheaves on $X_{\text{ét}}$, $e:S_1\cong\underline M$ (the locally constant sheaf, Lean `LCM X M`), $U$ an object of $X_{\text{ét}}$, $s\in S_3(U)$ and $P$ a finite étale $M$-torsor over $U$. A realization of $P$ over $s$ (Lean `Real S e s P`) is a section $y\in S_2(E)$, $E=P\to U\to X$, mapping to $s|_E$ with $\mathrm{act}_m^*y=y+m$ for all $m\in M$. Let $Z\cong\operatorname{Spec}R$, $M$ finite, $0\to S_1\to S_2\to S_3\to0$ exact on $Z_{\text{ét}}$ with $S_2$ injective, $e:S_1\cong\underline M$ and $s\in S_3(Z)$. There is a finite étale $M$-torsor $P$ over $Z$ with a realization over $s$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101. Stacks Project, chapter Descent (chapter PDF compiled 2026-07-14), Proposition 3.9 (tag 023N), p. 8. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_12.hex_cf.Def_WeilConjectures_P1Proper_TorsorClassReal

open WeilConjectures WeilConjectures.P1Proper
open WeilConjectures.P1Proper.TorsorClass
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Abelian FiniteFields.Etale TensorProduct
open Torsor0A5G WeilConjectures.Etale WeilConjectures.Etale.Torsor WeilConjectures.Etale.LocConstU
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false
universe u
variable {Z : Scheme.{u}} {M : Ab.{u + 1}}
variable [Finite M] {R : Type u} [CommRing R]

theorem WeilConjectures.P1Proper.TorsorClass.exists_real_affine (θ : Z ≅ SpecR R) {S' : ShortComplex (SmallEtaleAbelianSheaf Z)} (hS' : S'.ShortExact)
    [Injective S'.X₂] (e' : S'.X₁ ≅ LCM Z M) (s' : ToType (S'.X₃.obj.obj (op (topEtale Z)))) :
    ∃ P : FEtTorsor Z M, Nonempty (Real S' e' s' (U := topEtale Z) P) := by sorry
