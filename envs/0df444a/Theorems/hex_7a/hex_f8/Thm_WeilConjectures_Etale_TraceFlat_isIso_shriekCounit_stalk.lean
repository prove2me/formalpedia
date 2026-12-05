-- Prove2me | Theorems.hex_7a.hex_f8.Thm_WeilConjectures_Etale_TraceFlat_isIso_shriekCounit_stalk
-- name    : WeilConjectures.Etale.TraceFlat.isIso_shriekCounit_stalk
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:24.669748+00:00
-- url     : https://prove2.me/theorems/7af80b85-e9b8-59dd-90e4-a49c546070e7
-- title:
--   The counit of $j_!\dashv j^{*}$ is an isomorphism at points of the open
-- statement:
--   For an open immersion $j:U\to Y$ (universe $0$), a geometric point $v$ of $U$ with algebraically closed field and an abelian sheaf $H$ on $Y_{ét}$, the stalk at $j\circ v$ of the counit $j_!j^{*}H\to H$ is an isomorphism.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 70.3 (tag 03S5): for $j:U\to X$ étale, $(j_!F)_{\bar x}=\bigoplus_{j(\bar u)=\bar x}F_{\bar u}$, p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0c.hex_a3.Def_WeilConjectures_Etale_LowerShriek

open WeilConjectures WeilConjectures.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
variable {V P C : Scheme.{0}} (d : V ⟶ P) [IsOpenImmersion d] [IsClosedImmersion d]
  (p : P ⟶ V) (b : P ⟶ C) (a : V ⟶ C) (hd : d ≫ p = 𝟙 V) (ha : d ≫ b = a)
  {K : Type} [Field K] [IsAlgClosed K] (u : Spec (.of K) ⟶ V)
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.isIso_shriekCounit_stalk {U Y : Scheme.{0}} (j : U ⟶ Y) [IsOpenImmersion j]
    (v : Spec (.of K) ⟶ U) (H : SmallEtaleAbelianSheaf Y) :
    IsIso ((Scheme.pointSmallEtale (v ≫ j)).sheafFiber.map ((shriekAdj j).counit.app H)) := by sorry
