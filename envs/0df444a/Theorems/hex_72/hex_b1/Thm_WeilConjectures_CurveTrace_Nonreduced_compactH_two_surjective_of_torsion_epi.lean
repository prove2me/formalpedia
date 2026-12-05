-- Prove2me | Theorems.hex_72.hex_b1.Thm_WeilConjectures_CurveTrace_Nonreduced_compactH_two_surjective_of_torsion_epi
-- name    : WeilConjectures.CurveTrace.Nonreduced.compactH_two_surjective_of_torsion_epi
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:50:52.845993+00:00
-- url     : https://prove2.me/theorems/72b1d523-b3de-5222-af4b-0eed23c6fbb2
-- title:
--   $H^2_c$ of an epimorphism of $n$-torsion sheaves on a curve is surjective
-- statement:
--   In the setting of the section, for an epimorphism $u:F\to G$ with $nF=0$, the map $H^2(P,j_!F)\to H^2(P,j_!G)$ is surjective.
--   For an open immersion $j:X\to P$, `compactH j r` is the functor $F\mapsto H^r(P,j_!F)$; `HcTwo j n` is $H^2(P,j_!\mu_n)$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.2.8.1, pp. 224–225. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1c.hex_d1.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDefs

open WeilConjectures WeilConjectures.CurveTrace
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK (compactH)
variable {K : Type} [Field K] [IsAlgClosed K] {U P : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of K)) [IsProper p]
    (hDim : topologicalKrullDim U ≤ 1) (n : ℕ) (hn : (n : K) ≠ 0)
include p hDim hn

theorem WeilConjectures.CurveTrace.Nonreduced.compactH_two_surjective_of_torsion_epi
    {F G : SmallEtaleAbelianSheaf U} (u : F ⟶ G) [Epi u]
    (hNF : n • 𝟙 F = 0) :
    Function.Surjective ((compactH j 2).map u) := by sorry
