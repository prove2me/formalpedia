-- Prove2me | Theorems.hex_76.hex_c0.Thm_WeilConjectures_CompactTrace_nested_trace_base_change
-- name    : WeilConjectures.CompactTrace.nested_trace_base_change
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:49.194257+00:00
-- url     : https://prove2.me/theorems/76c0d337-1fc1-5a0f-9fd4-6d8ba216cef9
-- title:
--   Base change of a nested augmentation
-- statement:
--   For étale $a:W\to P$, $J:V\to W$, $j_2:U\to V$, a morphism $g:Y\to P$ and an abelian group $\Lambda$, the pullback along $g$ of $a_!J_!(\mathrm{aug}_{j_2})$ (with $\mathrm{aug}_{j_2}:j_{2!}\Lambda\to\Lambda$) corresponds, under `nestedFiberIso` and the isomorphism $g^*a_!J_!\Lambda\cong a_{Y!}J_{Y!}\Lambda$, to $a_{Y!}J_{Y!}(\mathrm{aug}_{j_{2,Y}})$.
-- source:
--   E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Springer, 1988, Chapter I, Lemma 8.2 (3): compatibility of $f_!$ with base change, p. 82 (PDF p. 98). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a1.hex_23.Def_WeilConjectures_CompactTrace_CompactTraceGeometricFiberComparison
import Definitions.hex_05.hex_75.Def_WeilConjectures_CompactTrace_NestedFiberIso

set_option autoImplicit false
open WeilConjectures
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK (etaleAug)

theorem WeilConjectures.CompactTrace.nested_trace_base_change {U V W P Y : Scheme.{0}}
    (a : W ⟶ P) [Etale a] (J : V ⟶ W) [Etale J] (j₂ : U ⟶ V) [Etale j₂] (g : Y ⟶ P)
    (Lambda : Ab.{1}) :
    (smallEtalePullback g).map ((shriek a).map ((shriek J).map (etaleAug j₂ Lambda))) ≫
        (WeilConjectures.CompactTrace.sourceFiberIso a J g Lambda).hom =
      (WeilConjectures.CompactTrace.nestedFiberIso a J j₂ g Lambda).hom ≫
        (shriek (pullback.snd a g)).map ((shriek (pullback.snd J (pullback.fst a g))).map
          (etaleAug (pullback.snd j₂ (pullback.fst J (pullback.fst a g))) Lambda)) := by sorry
