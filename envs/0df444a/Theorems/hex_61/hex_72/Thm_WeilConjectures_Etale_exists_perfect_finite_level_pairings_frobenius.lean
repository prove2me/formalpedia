-- Prove2me | Theorems.hex_61.hex_72.Thm_WeilConjectures_Etale_exists_perfect_finite_level_pairings_frobenius
-- name    : WeilConjectures.Etale.exists_perfect_finite_level_pairings_frobenius
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-05T13:15:10.261952+00:00
-- url     : https://prove2.me/theorems/6172882d-22be-5909-b594-6324ed44eb6f
-- title:
--   Perfect finite-level pairings compatible with the levels and with Frobenius
-- statement:
--   Let $k$ be a finite field of characteristic $p$, $q=|k|$, $\ell\neq p$ a prime and $f:Y\to\operatorname{Spec}k$ projective, smooth of relative dimension $n$ and geometrically irreducible. Let $Y_{\bar k}$ be the base change to an algebraic closure, $F$ the base change of the $q$-power Frobenius, $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$ and $Q=\mathbb Q_\ell/\mathbb Z_\ell$. There are biadditive pairings $\langle\,,\rangle_{\nu,i}:H^i(Y_{\bar k},\Lambda_\nu)\times H^{2n-i}(Y_{\bar k},\Lambda_\nu)\to Q$ such that for all $\nu$ and $i\le 2n$: $y\mapsto\langle\cdot,y\rangle_{\nu,i}$ is a bijection onto $\operatorname{Hom}(H^i(Y_{\bar k},\Lambda_\nu),Q)$; $\langle\operatorname{red}x,\operatorname{red}y\rangle_{\nu,i}=\ell\,\langle x,y\rangle_{\nu+1,i}$ for the reductions $\Lambda_{\nu+1}\to\Lambda_\nu$; and $\langle F^*x,F^*y\rangle_{\nu,i}=q^n\langle x,y\rangle_{\nu,i}$.
-- source:
--   P. Deligne, SGA 4½, « Cohomologie étale : les points de départ » (Arcata), VI 3.1; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVIII, 3.2.6.2. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_e8.hex_64.Def_FiniteFields_Etale_ExactPullback
import Definitions.hex_b6.hex_40.Def_FiniteFields_Etale_FiniteCoefficients
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_6f.hex_e5.Def_FiniteFields_Etale_Functoriality
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange
import Definitions.hex_c7.hex_2e.Def_WeilConjectures_Etale_Coefficients
import Definitions.hex_d8.hex_9e.Def_WeilConjectures_Etale_ConstructibleTorsionBasic
import Definitions.hex_0f.hex_05.Def_WeilConjectures_Etale_GeomCurveSystems
import Definitions.hex_42.hex_6a.Def_WeilConjectures_Etale_Pullback
import Definitions.hex_8d.hex_ef.Def_WeilConjectures_Etale_SmallEtaleInstances
import Definitions.hex_a8.hex_19.Def_WeilConjectures_PoincareDuality_CurveTraceExtDual
import Definitions.hex_d3.hex_1d.Def_WeilConjectures_PoincareDuality_CurveTracePairing
import Definitions.hex_b6.hex_63.Def_WeilConjectures_PoincareDuality_CurveTracePairingComplement
import Definitions.hex_b2.hex_49.Def_WeilConjectures_ProjectiveProper
import Definitions.hex_3b.hex_cb.Def_WeilConjectures_TraceFormula_LevelExactSequence

set_option autoImplicit false
open WeilConjectures
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality

theorem WeilConjectures.Etale.exists_perfect_finite_level_pairings_frobenius (ℓ : ℕ) [Fact ℓ.Prime] {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    {Y : Scheme.{0}} (f : Y ⟶ Spec (.of k)) (n : ℕ) [SmoothOfRelativeDimension n f] [GeometricallyIrreducible f]
    (hproj : WeilConjectures.IsProjectiveOver k f) (hℓ : ℓ ≠ p) :
    ∃ pairQ : ∀ ν i, Hfin ℓ (geom f) ν i →+ Hfin ℓ (geom f) ν (2 * n - i) →+ QlZl ℓ,
      (∀ ν i, i ≤ 2 * n → Function.Bijective (fun y ↦ (pairQ ν i).flip y)) ∧
      (∀ ν i, i ≤ 2 * n → ∀ x y, pairQ ν i (redH ℓ (geom f) ν i x) (redH ℓ (geom f) ν (2 * n - i) y)
        = ℓ • pairQ (ν + 1) i x y) ∧
      (∀ ν i, i ≤ 2 * n → ∀ x y, pairQ ν i (pullbackFin ℓ (geomFrob p f) ν i x)
        (pullbackFin ℓ (geomFrob p f) ν (2 * n - i) y) = (Nat.card k ^ n) • pairQ ν i x y) := by sorry
