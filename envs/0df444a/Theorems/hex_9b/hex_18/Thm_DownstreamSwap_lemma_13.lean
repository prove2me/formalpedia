-- Prove2me | Theorems.hex_9b.hex_18.Thm_DownstreamSwap_lemma_13
-- name    : DownstreamSwap.lemma_13
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T21:26:37.314481+00:00
-- url     : https://prove2.me/theorems/9b188c03-f88a-5085-b414-3f175f7da0b2
-- title:
--   Lemma 13 — an affine normalization of $C$ makes every $[0,1]$-valued affine utility $d\sqrt d$-Lipschitz in $\ell_\infty$
-- statement:
--   Let $C\subseteq\mathbb R^d$ be convex and compact. (a) There is an affine bijection $\Phi$ of $\mathbb R^d$ with $C'=\Phi(C)\subseteq[0,1]^d$ such that for every $f$ affine on $C$ with $f(C)\subseteq[0,1]$, the map $f\circ\Phi^{-1}$ satisfies $|f(\Phi^{-1}x)-f(\Phi^{-1}y)|\le d\sqrt d\,\|x-y\|_\infty$ for $x,y\in C'$. (b) Every $f$ affine on $[0,1]^d$ with $f([0,1]^d)\subseteq[0,1]$ is $1$-Lipschitz on $[0,1]^d$ in $\ell_\infty$.
--
--   Differences from the source:
--   - encoding: an affine bijection Φ : C → C′ ⊆ [0,1]^d → an affine equivalence Φ of R^d with C′ = Φ '' C ⊆ [0,1]^d; reason: an affine bijection of C onto C′ extends to one of R^d and every one of R^d restricts to one of C
--   - reading: Moreover if C′ = [0,1]^d then L ≤ 1 → every affine f : [0,1]^d → [0,1] is 1-Lipschitz on [0,1]^d in ℓ∞ (stated outside the ∃ Φ); reason: this is the fact the proof uses (an affine function bounded in [0,1] on a cube of side s is 1/s-Lipschitz); tied to the Φ of part (a) the clause could be made vacuous by a Φ with Φ(C) ≠ [0,1]^d
-- source:
--   Rivkin et al., Improved Multi-Dimensional Forecasting for Swap Regret, arXiv:2606.29533v1, Lemma 13, p. 26

import Mathlib
import Definitions.hex_51.hex_6e.Def_DownstreamSwap_Model

namespace DownstreamSwap

/-- **Lemma 13** (Rivkin et al., Improved Multi-Dimensional Forecasting for Swap Regret,
arXiv:2606.29533v1, Lemma 13, p. 26). Let `C ⊂ ℝ^d` be convex and compact. There exists an affine
bijection `Φ : C → C′ ⊆ [0,1]^d` such that for any affine utility `u(a, ·) : C → [0,1]`, the
transformed utility `u′(a, y) := u(a, Φ⁻¹(y))` is `L`-Lipschitz in the `ℓ∞` norm with
`L ≤ d√d`. Moreover if `C′ = [0,1]^d` then `L ≤ 1`.

**Formalization Note.**
* `Φ` is an affine equivalence of `ℝ^d` and `C′ = Φ '' C` (an affine bijection of `C` onto `C′`
  extends to one of `ℝ^d`, and conversely restricts).
* "`u′` is `L`-Lipschitz with `L ≤ d√d`" is `|u′ x − u′ y| ≤ d√d ‖x − y‖_∞` on `C′`, for every
  `f = u(a, ·)` affine on `C` with values in `[0,1]` on `C`.
* "Moreover if `C′ = [0,1]^d` then `L ≤ 1`" is read as the statement about the cube that the proof
  gives ("any affine function bounded in `[0,1]` is `1/s`-Lipschitz on an axis-aligned cube of side
  `s`"): every affine `f : [0,1]^d → [0,1]` is `1`-Lipschitz in `ℓ∞`. Read as a property of the
  `Φ` of the first part it could be made vacuous by choosing `Φ '' C ≠ [0,1]^d`.
-/
theorem lemma_13 (d : ℕ) (C : Set (Fin d → ℝ)) (hconv : Convex ℝ C) (hcomp : IsCompact C) :
    (∃ Φ : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ), Φ '' C ⊆ cube d ∧
      ∀ f : (Fin d → ℝ) → ℝ, IsAffineOn C f → (∀ y ∈ C, f y ∈ Set.Icc (0 : ℝ) 1) →
        ∀ x ∈ Φ '' C, ∀ y ∈ Φ '' C,
          |f (Φ.symm x) - f (Φ.symm y)| ≤ d * Real.sqrt d * ‖x - y‖) ∧
    (∀ f : (Fin d → ℝ) → ℝ, IsAffineOn (cube d) f → (∀ y ∈ cube d, f y ∈ Set.Icc (0 : ℝ) 1) →
      ∀ x ∈ cube d, ∀ y ∈ cube d, |f x - f y| ≤ 1 * ‖x - y‖) := by sorry

end DownstreamSwap
