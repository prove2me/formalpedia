-- Prove2me | Theorems.hex_6b.hex_bd.Thm_IDPDilation_objective_convex_extensible
-- name    : IDPDilation.objective_convex_extensible
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:55:52.733819+00:00
-- url     : https://prove2.me/theorems/6bbd9a6d-0468-4f66-81ab-2663ebd4d1e3
-- title:
--   The fixed-phase first-stage objective $v\mapsto g(\hat r+Mv)+h(-Cv)$ is convex extensible (Ligthart, proof of Lemma 18)
-- statement:
--   Let $C\in\mathbb Z^{d\times p}$, $M\in\mathbb Z_{\ge0}$, and $\hat r\in\mathbb Z^p$. Let $g:\mathbb R^p\to\mathbb R$ be convex. Let $h:\mathbb Z^d\to\overline{\mathbb R}$ be convex extensible on the lattice points $\{-Cv: v\in\mathbb Z^p\}$: there is a function $H:\mathbb R^d\to\overline{\mathbb R}$ with convex epigraph and $H(-Cv)=h(-Cv)$ for all $v\in\mathbb Z^p$. Then the function
--
--   $$\varphi:\mathbb Z^p\to\overline{\mathbb R},\qquad \varphi(v)=g(\hat r+Mv)+h(-Cv),$$
--
--   is convex extensible on all of $\mathbb Z^p$.
--
--   In Ligthart's algorithmic framework (Lemma 18), $h$ is the value function of the second stage. After the first-stage variables are fixed to the residue class $\hat r$ modulo the period $M$, $\varphi$ is the objective of the reduced low-dimensional problem (16). Its convex extensibility, inherited from the periodic convexity of $h$, is what allows (16) to be solved by an algorithm for convex integer minimization in fixed dimension.
--
--   **Formalization Note** Convex extensibility is the platform's `ConvexExtensibleOnExt`: an extension with values in $\mathbb R\cup\{\pm\infty\}$ and convex epigraph. The hypothesis on $h$ is required only on the points $-Cv$ with $v$ integral, which is weaker than requiring it on all of $\mathbb Z^d\cap\{-Cv:v\in\mathbb R^p\}$.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, p. 21, proof of Lemma 18: 'By assumption, h is convex extensible on Z^n ∩ S for S = {−Cv : v ∈ R^p} ... Now, it follows that the objective v ↦ g(r̂ + Mv) + h(−Cv) of (16) is convex extensible.' Convex extensibility in the extended-real sense of the platform definition ConvexExtensibleOnExt.

import Mathlib
import Definitions.hex_53.hex_94.Def_FourBlockIP_FPT_Convexity

namespace IDPDilation

open FourBlockIP.FPT

theorem objective_convex_extensible {p d : ℕ} (C : Matrix (Fin d) (Fin p) ℤ) (M : ℕ)
    (rhat : Fin p → ℤ) (g : (Fin p → ℝ) → ℝ) (hg : ConvexOn ℝ Set.univ g)
    (h : (Fin d → ℤ) → EReal)
    (hh : ConvexExtensibleOnExt h (Set.range (fun v : Fin p → ℤ => fun i => -∑ j, C i j * v j))) :
    ConvexExtensibleOnExt
      (fun v : Fin p → ℤ => (g (castVec (rhat + (M : ℤ) • v)) : EReal) +
        h (fun i => -∑ j, C i j * v j)) Set.univ := by sorry

end IDPDilation
