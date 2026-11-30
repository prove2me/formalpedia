-- Prove2me | Theorems.hex_4c.hex_e1.Thm_OAI_ShortEgyptian_depth_bound
-- name    : OAI.ShortEgyptian.depth_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-16T00:23:55.626632+00:00
-- url     : https://prove2.me/theorems/4ce11117-9a66-4889-988b-c217fd73a92d
-- title:
--   The number of scale levels is $O(\log S)$
-- statement:
--   Let $d_X=204206$ be the fixed dimension constant of the construction; in the development $d_X=d_M+2$ with $d_M=(2\cdot1000+2)(100+2)=204204$. For real $S$ let $m(S)=\lfloor S/\log S\rfloor$, and define the *depth*
--
--   $$\operatorname{depth}(S)=\Bigl\lceil\frac{d_X\,S-m(S)}{m(S)/10000}\Bigr\rceil .$$
--
--   This is the number of steps of length $m(S)/10000$ needed to lower the exponent of the scale levels $\exp\bigl(d_XS-j\,m(S)/10000\bigr)$, $j=0,1,2,\dots$, from $d_XS$ down to $m(S)$.
--
--   **Theorem.** If $S>0$, $\log S\ge1$ and
--
--   $$\frac{S}{2\log S}\le m(S)\le S,$$
--
--   then
--
--   $$
--   \operatorname{depth}(S)\;\le\;3\cdot d_X\cdot 10000\cdot\log S .
--   $$
--
--   The depth is the number of scales at which Fourier-bad moduli have to be controlled simultaneously. The lemma shows that it grows only logarithmically in $S$. This is what makes a union bound over all scales affordable, namely $\operatorname{depth}(S)\,e^{-m(S)/250}<\frac12$ for large $S$.
--
--   **Formalization Note** $m(S)$ is `scaleM S` (a natural-number floor), $d_X$ is the irreducible constant `dimX`, and the depth uses the natural-number ceiling `⌈·⌉₊`, which is $0$ for negative arguments.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/NumberTheory/ShortEgyptian/ScaleGeometry.lean#L78-L92

import Mathlib
import Definitions.hex_3c.hex_31.Def_ShortEgyptianFractions
import Definitions.hex_b3.hex_24.Def_OAI_NumberTheory_ShortEgyptian_Basic
import Definitions.hex_b1.hex_00.Def_OAI_NumberTheory_ShortEgyptian_FirstDerivative
import Definitions.hex_7a.hex_6d.Def_OAI_NumberTheory_ShortEgyptian_ReciprocalDifferences
import Definitions.hex_c6.hex_de.Def_OAI_NumberTheory_ShortEgyptian_IntervalDifferencing
import Definitions.hex_1b.hex_36.Def_OAI_NumberTheory_ShortEgyptian_IteratedDifferencing
import Definitions.hex_e3.hex_5e.Def_OAI_NumberTheory_ShortEgyptian_ParameterBounds
import Definitions.hex_b6.hex_9c.Def_OAI_NumberTheory_ShortEgyptian_FourierDiscrepancy
import Definitions.hex_f4.hex_b3.Def_OAI_NumberTheory_ShortEgyptian_WindowSpectrum
import Definitions.hex_12.hex_12.Def_OAI_NumberTheory_ShortEgyptian_WindowDiscrepancy
import Definitions.hex_f8.hex_ae.Def_OAI_NumberTheory_ShortEgyptian_EmpiricalDiscrepancy
import Definitions.hex_ae.hex_7f.Def_OAI_NumberTheory_ShortEgyptian_DivisorWeights
import Definitions.hex_e4.hex_7d.Def_OAI_NumberTheory_ShortEgyptian_TruncatedDivisors
import Definitions.hex_3b.hex_df.Def_OAI_NumberTheory_ShortEgyptian_SmoothBounds
import Definitions.hex_92.hex_35.Def_OAI_NumberTheory_ShortEgyptian_DivisorMoments
import Definitions.hex_11.hex_2f.Def_OAI_NumberTheory_ShortEgyptian_PrimeLists
import Definitions.hex_79.hex_d3.Def_OAI_NumberTheory_ShortEgyptian_PrimeProducts
import Definitions.hex_f0.hex_c1.Def_OAI_NumberTheory_ShortEgyptian_HammingDistance
import Definitions.hex_e4.hex_f7.Def_OAI_NumberTheory_ShortEgyptian_SamplePartitions
import Definitions.hex_9d.hex_a4.Def_OAI_NumberTheory_ShortEgyptian_ProductCorrelations
import Definitions.hex_9e.hex_c1.Def_OAI_NumberTheory_ShortEgyptian_ListSelection
import Definitions.hex_cf.hex_95.Def_OAI_NumberTheory_ShortEgyptian_LevelSelection
import Definitions.hex_b6.hex_43.Def_OAI_NumberTheory_ShortEgyptian_ListConstruction
import Definitions.hex_09.hex_aa.Def_OAI_NumberTheory_ShortEgyptian_ScaleGeometry

open OAI OAI.ShortEgyptian
open scoped BigOperators
open Finset Classical Filter Topology

theorem OAI.ShortEgyptian.depth_bound (S : ℝ) (hS : 0 < S) (hlog : 1 ≤ Real.log S)
    (hm : S/(2*Real.log S) ≤ (scaleM S:ℝ)) (hmS : (scaleM S:ℝ) ≤ S) :
    (depth S:ℝ) ≤ (3*(dimX:ℝ)*10000)*Real.log S := by sorry
