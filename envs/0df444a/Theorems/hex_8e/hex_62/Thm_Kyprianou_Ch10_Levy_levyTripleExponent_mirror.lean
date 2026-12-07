-- Prove2me | Theorems.hex_8e.hex_62.Thm_Kyprianou_Ch10_Levy_levyTripleExponent_mirror
-- name    : Kyprianou.Ch10.Levy.levyTripleExponent_mirror
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T00:51:08.081338+00:00
-- url     : https://prove2.me/theorems/8e62fcf6-905c-5ff8-a226-091a0f6f771e
-- title:
--   Characteristic exponent of a Levy-Khintchine triple under sign reversal
-- statement:
--   Let $T = (b, \sigma^2, \nu)$ be a L\u00e9vy--Khintchine triple and let $\nu^{-}$ be the mirror of $\nu$ under negation, assumed to be a L\u00e9vy measure. Then evaluating the characteristic exponent of $T$ at $-\xi$ equals evaluating the characteristic exponent of the mirrored triple $T' = (-b, \sigma^2, \nu^{-})$ at $\xi$:
--
--   $$\psi_T(-\xi) = \psi_{T'}(\xi).$$
--
--   The drift and Gaussian terms match by sign, and the jump integrals match by the change of variables $x \mapsto -x$, since the compensated integrand satisfies $f_\xi(-x) = f_{-\xi}(x)$. This pure-analysis identity is the sign mirror behind the Laplace identification in the L\u00e9vy--Khintchine existence theorem for spectrally positive L\u00e9vy processes in Kyprianou Chapter 10; it involves no process, no cadlag paths and no jumps.
--
--   **Formalization Note** The exponent is $Kyprianou.Ch01.levyTripleExponent$; the mirrored triple is built from the hypothesis $h$ that $\nu^{-}$ is a L\u00e9vy measure.
-- source:
--   Kyprianou (2006), Fluctuations of Levy Processes with Applications, Chapter 10; Ch10 Build 5 scope (SCOPE.md Block F, F1-algebra), Levy-Khintchine existence.

import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_80.hex_55.Def_LeanLevy_Levy_LevyKhintchine
import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure

theorem Kyprianou.Ch10.Levy.levyTripleExponent_mirror (T : ProbabilityTheory.LevyKhintchineTriple) (ξ : ℝ) (h : ProbabilityTheory.IsLevyMeasure (T.levyMeasure.map Neg.neg)) : Kyprianou.Ch01.levyTripleExponent T (-ξ) = Kyprianou.Ch01.levyTripleExponent ⟨-T.drift, T.gaussianVariance, T.levyMeasure.map Neg.neg, h⟩ ξ := by sorry
