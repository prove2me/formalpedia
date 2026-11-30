-- Prove2me | Theorems.hex_d2.hex_67.Thm_OAI_ShortEgyptian_random_error_sum
-- name    : OAI.ShortEgyptian.random_error_sum
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-16T00:08:20.463524+00:00
-- url     : https://prove2.me/theorems/d267a688-807b-4cdb-90ca-9972224d69e7
-- title:
--   Three exponential error terms sum to at most $e^{-\min(m,V)/100}$
-- statement:
--   Let $m$ and $V$ be real numbers with $\min(m,V)\ge100$. Then
--
--   $$
--   e^{-m/16}+e^{-V/20}+e^{-V/5}\ \le\ e^{-\min(m,V)/100}.
--   $$
--
--   This collects the three error terms of the second-moment argument for random subset products, namely the Hamming-tail term $e^{-m/16}$ and the two terms of the pair-correlation bound, into a single exponential in $\min(m,V)$.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/NumberTheory/ShortEgyptian/RandomBounds.lean#L123-L140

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

theorem OAI.ShortEgyptian.random_error_sum (m V : ℝ) (hw : 100 ≤ min m V) :
    Real.exp (-m/16)+Real.exp (-(1/20:ℝ)*V)+Real.exp (-(1/5:ℝ)*V) ≤
      Real.exp (-(1/100:ℝ)*min m V) := by sorry
