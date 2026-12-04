-- Prove2me | Theorems.hex_bc.hex_de.Thm_FiniteEnergyPlane_isAlmostComplexOn_pullback_of_bijective_fderiv
-- name    : FiniteEnergyPlane.isAlmostComplexOn_pullback_of_bijective_fderiv
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-03T20:30:32.676684+00:00
-- url     : https://prove2.me/theorems/bcde8d2d-cc34-57de-8452-b315379fe2ca
-- title:
--   Pulling back an almost complex structure by a local diffeomorphism
-- statement:
--   Let $E,F$ be finite-dimensional real normed spaces, $W\subseteq E$, and $J$ a smooth almost complex structure on $W$ ($W$ open, $J$ smooth on $W$, $J(x)^2=-1$). Let $O\subseteq F$ be open and $f:F\to E$ be $C^\infty$ on $O$ with $f(O)\subseteq W$ and $Df(p)$ bijective for all $p\in O$. Put
--   $$J'(p)=Df(p)^{-1}\circ J(f(p))\circ Df(p)\qquad(p\in O).$$
--   Then:
--   1. $J'$ is a smooth almost complex structure on $O$;
--   2. if $U\subseteq\mathbb{C}$ and $u:\mathbb{C}\to F$ maps $U$ into $O$, is differentiable at every point of $U$, and $f\circ u$ is $J$-holomorphic on $U$, then $u$ is $J'$-holomorphic on $U$;
--   3. if $p\in O$ and $L\subseteq F$ is a linear subspace with $E=Df(p)L\oplus J(f(p))\,Df(p)L$, then $F=L\oplus J'(p)L$.
--
--   Role: transports almost complex structures, pseudoholomorphic maps and totally real subspaces through a local diffeomorphism.
--
--   **Formalization Note** $Df(p)^{-1}$ is `(fderiv ℝ f p).inverse` (`ContinuousLinearMap.inverse`). Almost complex and $J$-holomorphic are `JHolomorphic.IsAlmostComplexOn` and `JHolomorphic.IsJHolomorphicOn`; direct sums are `IsCompl` of submodules, with images given by `Submodule.map`.
-- source:
--   Standard; auxiliary lemma for Hofer (1993), Section 3.3

import Definitions.hex_15.hex_9a.Def_JHolomorphic_Setting
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace FiniteEnergyPlane

open scoped ContDiff

/-- Pulling an almost complex structure back by a local diffeomorphism. Let `J` be a smooth almost complex
structure on an open set `W` of a finite-dimensional real vector space `E`, and let `f : F → E` be `C^∞` on
an open set `O ⊆ F`, with `f(O) ⊆ W` and bijective derivative at every point of `O`. Put
`J' p = (Df p)⁻¹ ∘ J(f p) ∘ Df p`. Then `J'` is a smooth almost complex structure on `O`; a map `u` with values
in `O`, differentiable on `U`, is `J'`-holomorphic on `U` whenever `f ∘ u` is `J`-holomorphic on `U`; and a
subspace `L` of `F` satisfies `F = L ⊕ J'(p) L` at `p ∈ O` whenever its image `Df(p) L` satisfies
`E = Df(p) L ⊕ J(f p) Df(p) L`. -/
theorem isAlmostComplexOn_pullback_of_bijective_fderiv {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (J : E → E →L[ℝ] E) (W : Set E)
    (hJ : JHolomorphic.IsAlmostComplexOn J W) (f : F → E) (O : Set F) (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) (hfW : Set.MapsTo f O W)
    (hbij : ∀ p ∈ O, Function.Bijective (fderiv ℝ f p)) :
    JHolomorphic.IsAlmostComplexOn
        (fun p => (fderiv ℝ f p).inverse.comp ((J (f p)).comp (fderiv ℝ f p))) O ∧
      (∀ (U : Set ℂ) (u : ℂ → F), Set.MapsTo u U O → (∀ z ∈ U, DifferentiableAt ℝ u z) →
        JHolomorphic.IsJHolomorphicOn J U (fun z => f (u z)) →
        JHolomorphic.IsJHolomorphicOn
          (fun p => (fderiv ℝ f p).inverse.comp ((J (f p)).comp (fderiv ℝ f p))) U u) ∧
      ∀ p ∈ O, ∀ L : Submodule ℝ F,
        IsCompl (L.map (fderiv ℝ f p : F →ₗ[ℝ] E))
          ((L.map (fderiv ℝ f p : F →ₗ[ℝ] E)).map (J (f p) : E →ₗ[ℝ] E)) →
        IsCompl L (L.map (((fderiv ℝ f p).inverse.comp ((J (f p)).comp (fderiv ℝ f p)) :
          F →L[ℝ] F) : F →ₗ[ℝ] F)) := by
  sorry

end FiniteEnergyPlane
