-- Prove2me | Theorems.hex_6b.hex_ef.Thm_WeilConjectures_CurveTrace_Nonreduced_q2_scalar_component_sum_bijective
-- name    : WeilConjectures.CurveTrace.Nonreduced.q2_scalar_component_sum_bijective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T02:30:24.221088+00:00
-- url     : https://prove2.me/theorems/6bef97a4-aed3-5162-98c4-dcb920bb00a0
-- title:
--   $H^2_c$ of a curve is the sum of the $H^2_c$ of opens in its components
-- statement:
--   Let $k$ be algebraically closed, $j:X\to P$ an open immersion of dense image, $p$ proper, $\dim P\le1$, $X$ with finitely many irreducible components, nonempty opens $U_i$ in each component $i$, and $n\ge1$ invertible. The map $\prod_iH^2(P,(jU_i)_!\mu_n)\to H^2(P,j_!\mu_n)$, $(z_i)\mapsto\sum_i$ (image of $z_i$), is bijective.
--   `q2OpenSheafMap u j n` is the inclusion $(ju)_!\mu_n\to j_!\mu_n$ of compactly supported Kummer coefficients along an open immersion $u$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, Lemma 1.1.4, p. 307; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.16.3, p. 220. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Theorems.hex_2c.hex_dc.Thm_WeilConjectures_CurveTrace_Nonreduced_muRestriction_isIso
import Mathlib
import Definitions.hex_e2.hex_6c.Def_WeilConjectures_CurveTrace_Nonreduced_Q2OpenSheafMap

open WeilConjectures WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.Nonreduced
set_option autoImplicit false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry Topology
open FiniteFields.Etale WeilConjectures.Etale

theorem WeilConjectures.CurveTrace.Nonreduced.q2_scalar_component_sum_bijective {k : Type} [Field k] [IsAlgClosed k]
    {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of k)) [IsProper p] (hDim : topologicalKrullDim P ≤ 1)
    (hDense : DenseRange j) [Fintype (irreducibleComponents X)]
    (U : irreducibleComponents X → X.Opens) (hU : ∀ i, (U i : Set X).Nonempty)
    (hSub : ∀ i, (U i : Set X) ⊆ (i : Set X)) (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0) :
    letI hMu : ∀ i, IsIso (muRestriction (U i).ι n) :=
      fun i => muRestriction_isIso (U i).ι (j ≫ p) n hn
    Function.Bijective (fun z : ∀ i, HcTwo ((U i).ι ≫ j) n =>
      ∑ i, Sheaf.H.map (q2OpenSheafMap (U i).ι j n) 2 (z i)) := by sorry
