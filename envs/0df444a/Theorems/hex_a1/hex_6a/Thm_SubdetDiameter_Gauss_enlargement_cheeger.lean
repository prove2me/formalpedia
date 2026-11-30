-- Prove2me | Theorems.hex_a1.hex_6a.Thm_SubdetDiameter_Gauss_enlargement_cheeger
-- name    : SubdetDiameter.Gauss.enlargement_cheeger
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:35:55.614912+00:00
-- url     : https://prove2.me/theorems/a16ab055-651c-51e1-b5bd-1dfd9570df72
-- title:
--   Gaussian enlargement: a set of measure $p\le 1/2$ gains $\varepsilon\sqrt{2/\pi}\,p\,e^{-\varepsilon^2/2}$
-- statement:
--   Let $\gamma_n$ denote the standard Gaussian measure on $\mathbb R^n$. Let $X\subseteq\mathbb R^n$ be closed with $0<p=\gamma_n(X)\le 1/2$. Then for every $\varepsilon>0$
--
--   $$\gamma_n\big(\{x : \operatorname{dist}(x,X)<\varepsilon\}\big)\ \ge\ p+\varepsilon\sqrt{\tfrac{2}{\pi}}\,p\,e^{-\varepsilon^2/2}.$$
--
--   This is a consequence of Borell's Gaussian isoperimetric inequality $\gamma_n(X_\varepsilon)\ge\Phi(\Phi^{-1}(p)+\varepsilon)$ together with the Mills-ratio bound $1-\Phi(s)\le\sqrt{\pi/2}\,\varphi(s)$ for $s\ge0$. It plays the role of Lemmas 4-6 of the source (Lévy's isoperimetric inequality on the sphere giving $D(S)/\mathrm{vol}(S)\ge\sqrt{2n/\pi}$); the constant $\sqrt{2/\pi}$ is the same.
-- source:
--   Bonifas, Di Summa, Eisenbrand, Hähnle, Niemeier, On Sub-determinants and the Diameter of Polyhedra, Discrete Comput Geom 52 (2014) 102-115, https://doi.org/10.1007/s00454-014-9601-x (arXiv:1108.4272v2), p. 6-8, Lemmas 4-6, Gaussian form; Borell's inequality: platform theorem RobustOpt2009.MatrixChance.borell_enlargement_B_5

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model

open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory

namespace SubdetDiameter.Gauss

theorem enlargement_cheeger (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))) (hX : IsClosed X)
    (hpos : 0 < (stdGaussian (EuclideanSpace ℝ (Fin n)) X).toReal)
    (hhalf : (stdGaussian (EuclideanSpace ℝ (Fin n)) X).toReal ≤ 1 / 2)
    (ε : ℝ) (hε : 0 < ε) :
    (stdGaussian (EuclideanSpace ℝ (Fin n)) X).toReal +
        ε * Real.sqrt (2 / Real.pi) * (stdGaussian (EuclideanSpace ℝ (Fin n)) X).toReal *
          Real.exp (-ε ^ 2 / 2) ≤
      (stdGaussian (EuclideanSpace ℝ (Fin n)) {x | Metric.infDist x X < ε}).toReal := by sorry

end SubdetDiameter.Gauss
