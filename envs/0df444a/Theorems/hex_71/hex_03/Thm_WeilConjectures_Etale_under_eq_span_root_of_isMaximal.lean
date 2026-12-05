-- Prove2me | Theorems.hex_71.hex_03.Thm_WeilConjectures_Etale_under_eq_span_root_of_isMaximal
-- name    : WeilConjectures.Etale.under_eq_span_root_of_isMaximal
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T03:44:05.603639+00:00
-- url     : https://prove2.me/theorems/7103ef9f-6b26-5712-8cb7-42cfc0bd3f1f
-- title:
--   Maximal ideals of $S$ lie over $(y)$
-- statement:
--   Notation: for $\pi\in A$ and $e,d\ge1$, $A_1=A[x]/(x^e-\pi)$ and $O_1=A[y]/(y^{ed}-\pi)$, an $A_1$-algebra through $x\mapsto y^d$ (`adjoinRootPowMap`); for an $A$-algebra $B$ with $\pi=w\,\pi_B^e$ in $B$ ($w$ a unit), $B'=B[t]/(t^e-w)$, an $A_1$-algebra through $x\mapsto\pi_Bt$ (`adjoinRootUniformizerMap`); $R_1=B\otimes_AO_1$ and $S=O_1\otimes_{A_1}B'$. Let $A$ be a discrete valuation ring with uniformizer $\pi$ and $B$ local with maximal ideal $(\pi_B)$, $e,d>0$. Every maximal ideal of $S$ contracts to the ideal $(y)$ of $O_1$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 116.4 (tag 0BRM), Abhyankar's lemma, last paragraph of the proof, p. 344. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_05.hex_27.Def_WeilConjectures_Etale_FormallyUnramifiedAdjoinRootPowTensorDefs

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open Polynomial TensorProduct IsLocalRing
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [IsLocalRing B]
  (π : A) (πB : B) (hπB : maximalIdeal B = Ideal.span {πB}) (e d : ℕ) (he : 0 < e) (hd : 0 < d) (w : Bˣ)
  (hw : algebraMap A B π = w * πB ^ e)
include hπB he hd

theorem WeilConjectures.Etale.under_eq_span_root_of_isMaximal [IsDomain A] [IsDiscreteValuationRing A]
    (hπ : Irreducible π)
    (Q : Ideal (letI := (adjoinRootPowMap π e d).toAlgebra
      letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
      AdjoinRoot (X ^ (e * d) - C π) ⊗[AdjoinRoot (X ^ e - C π)] AdjoinRoot (X ^ e - C (w : B))))
    [Q.IsMaximal] :
    letI := (adjoinRootPowMap π e d).toAlgebra
    letI := (adjoinRootUniformizerMap π πB e w hw).toAlgebra
    Q.under (AdjoinRoot (X ^ (e * d) - C π)) =
      Ideal.span {AdjoinRoot.root (X ^ (e * d) - C π)} := by sorry
