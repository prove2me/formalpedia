-- Prove2me | Theorems.hex_a2.hex_f1.Thm_WeilConjectures_Etale_higher_openCounit_jointly_epi
-- name    : WeilConjectures.Etale.higher_openCounit_jointly_epi
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T15:51:26.358975+00:00
-- url     : https://prove2.me/theorems/a2f1c14d-1605-5abe-85f3-511ca4985193
-- title:
--   Top-degree compactly supported images of open counits along a finite open cover are jointly epimorphic
-- statement:
--   Let $\iota_i:W_i\to X$ ($i<m$) be open immersions covering $X$, $f=p\circ j:X\to S$ with $j$ an open immersion and $p$ proper and locally projective over a perfect field $K$, $S$ locally Noetherian, the fibres of $f$ of dimension $\le d$, and $\ell$ invertible on $S$. For $\nu\in\mathbb N$ let $\kappa_i:\iota_{i!}\Lambda_{W_i,\nu}\to\Lambda_{X,\nu}$ be the counit (`openCounitLevels`). If two maps $\alpha,\beta:R^{2d}(j,p)_!\Lambda_{X,\nu}\to T$ satisfy $\alpha\circ R^{2d}(j,p)_!(\kappa_i)=\beta\circ R^{2d}(j,p)_!(\kappa_i)$ for every $i$, then $\alpha=\beta$.
--   $\Lambda_{X,\nu}$ denotes the constant étale sheaf $\mathbb Z/\ell^{\nu+1}$ on $X$ (`(CurveTr.Dsh ℓ X).obj ν`), the levels of the system $\nu\mapsto\Lambda_\nu$ with transition maps multiplication by $\ell$.
-- source:
--   SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, Lemma 2.2, p. 355; Exp. XVII, 6.2.9, pp. 266–267. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_5b.hex_38.Def_WeilConjectures_Etale_OpenCounitConst

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.higher_openCounit_jointly_epi (ℓ : ℕ) [Fact ℓ.Prime] {X P S : Scheme.{0}} {m : ℕ}
    (W : Fin m → Scheme.{0}) (ι : ∀ i, W i ⟶ X) [∀ i, IsOpenImmersion (ι i)]
    (hcov : ∀ x : X, ∃ i, x ∈ Set.range (ι i))
    (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) [IsLocallyNoetherian S] [IsProper p]
    (K : Type) [Field K] [PerfectField K] (hp : WeilConjectures.TraceFormula.Additivity.LocallyProjective K p) (d : ℕ)
    (hd : ∀ s : S, topologicalKrullDim ↥((j ≫ p).base ⁻¹' {s}) ≤ d) (hℓ : IsUnit (ℓ : Γ(S, ⊤))) (ν : ℕ)
    {T : SmallEtaleAbelianSheaf S}
    (α β : (RfShriek.higher j p (2 * d)).obj ((CurveTr.Dsh ℓ X).obj ν) ⟶ T)
    (h : ∀ i, (RfShriek.higher j p (2 * d)).map ((openCounitLevels ℓ (ι i)).app ν) ≫ α =
      (RfShriek.higher j p (2 * d)).map ((openCounitLevels ℓ (ι i)).app ν) ≫ β) :
    α = β := by sorry
