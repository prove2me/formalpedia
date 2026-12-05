-- Prove2me | Theorems.hex_b4.hex_9c.Thm_WeilConjectures_PoincareDuality_TraceFK_lerayShriekAb_single_bound
-- name    : WeilConjectures.PoincareDuality.TraceFK.lerayShriekAb_single_bound
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:54:14.839407+00:00
-- url     : https://prove2.me/theorems/b49c6dfa-7596-574c-a09f-3a720e7cc32d
-- title:
--   Bounds for compactly supported pushforward of a single sheaf
-- statement:
--   Here `lerayShriekAb j p` $=Rp_*\circ j_!$ is compactly supported pushforward along an open $j:X\to P$ followed by $p:P\to S$, and `constantLevelComplex ℓ X` the system of constant sheaves $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$ in degree 0. For an $\ell$-power torsion sheaf $G$ in degree $i$, for $p$ proper and locally projective over a perfect field, $S$ locally noetherian, fibres of $X$ over $S$ of dimension at most $d$ and $\ell$ invertible on $S$, $Rp_*j_!G[-i]$ is concentrated in degrees $[i,i+2d]$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4a.hex_44.Def_WeilConjectures_TraceFormula_AdditivityCompactLocal

open WeilConjectures
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale DerivedCategory
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.CurveTrace
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.lerayShriekAb_single_bound {K : Type} [Field K] [PerfectField K]
    {X P S : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S)
    [IsLocallyNoetherian S] [IsProper p] (hp : LocallyProjective K p)
    (d ℓ : ℕ) (hd : ∀ s : S, topologicalKrullDim ↥((j ≫ p).base ⁻¹' {s}) ≤ d)
    (hℓ : IsUnit (ℓ : Γ(S, ⊤))) (G : SmallEtaleAbelianSheaf X)
    (hG : ∃ N : ℕ, (ℓ ^ N) • 𝟙 G = 0) (i : ℤ) :
    ((derivedPush p).obj ((DerivedCategory.Plus.singleFunctor _ i).obj ((shriek j).obj G))).IsLE
      (i + 2 * (d : ℤ)) := by sorry
