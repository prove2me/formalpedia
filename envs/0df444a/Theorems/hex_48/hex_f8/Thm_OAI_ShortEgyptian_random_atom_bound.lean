-- Prove2me | Theorems.hex_48.hex_f8.Thm_OAI_ShortEgyptian_random_atom_bound
-- name    : OAI.ShortEgyptian.random_atom_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-16T00:07:36.23653+00:00
-- url     : https://prove2.me/theorems/48f8ad60-0448-49b7-821f-f26d84f9e7cc
-- title:
--   Atom bound $s^s/P^s\le e^{-7V/10}$ for $P\ge S^{99}$
-- statement:
--   Let $S,V,P$ be real numbers and $s$ a natural number such that $S\ge2$, $P\ge S^{99}$, $s\le S$ and
--   $$s\ge\frac{V}{140\log S}.$$
--   Then
--
--   $$
--   \frac{s^{s}}{P^{s}}\ \le\ e^{-7V/10}.
--   $$
--
--   With $P=|A|$ the number of available primes and $s$ the number of fresh coordinates, the left side is the atom bound $s^s/|A|^s$, an upper bound for the probability that a product of $s$ independent random primes takes any prescribed value. The inequality shows that this probability is exponentially small in $V$.
--
--   **Formalization Note** Powers are natural-number powers; for $s=0$ the left side is $1$, and the hypothesis then forces $V\le0$. The denominator is positive since $P\ge S^{99}>0$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/NumberTheory/ShortEgyptian/RandomBounds.lean#L82-L105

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

open OAI OAI.ShortEgyptian
universe uJ uA
open scoped BigOperators
open Finset
attribute [local instance] Classical.propDecidable

theorem OAI.ShortEgyptian.random_atom_bound (S V P : ℝ) (s : ℕ) (hS : 2 ≤ S)
    (hP : S^99 ≤ P) (hsS : (s:ℝ) ≤ S) (hs : V/(140*Real.log S) ≤ (s:ℝ)) :
    (s:ℝ)^s/P^s ≤ Real.exp (-(7/10:ℝ)*V) := by sorry
