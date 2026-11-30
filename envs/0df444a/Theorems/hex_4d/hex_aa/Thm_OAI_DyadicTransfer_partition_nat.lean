-- Prove2me | Theorems.hex_4d.hex_aa.Thm_OAI_DyadicTransfer_partition_nat
-- name    : OAI.DyadicTransfer.partition_nat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T07:15:46.379965+00:00
-- url     : https://prove2.me/theorems/4daa1729-4e62-4093-ae86-f1ee025f42db
-- title:
--   Dyadic Transfer: partition nat
-- statement:
--   The Dyadic Transfer construction uses the partition nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/Hecke/PrimeExtraction.lean#L419-L431
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/Hecke/PrimeExtraction.lean#L419-L431

import Definitions.hex_c0.hex_98.Def_OAI_NumberTheory_DirichletL_Hecke_LocalEulerIdentities
import Definitions.hex_cb.hex_15.Def_OAI_NumberTheory_DirichletL_Hecke_PrimeExtraction
set_option autoImplicit false
open OAI
noncomputable section
open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open scoped Classical
open Filter Real Asymptotics
open ActualEisensteinCubic
open Filter
open ActualEisensteinCubic RationalPrimeExtraction ShortDraftLatticeCount
open ActualEisensteinCubic ShortDraftLatticeCount
open Filter
open scoped Topology
open EisensteinEmbedding ConcreteTraceCRT ActualEisensteinCubic
open MulChar AddChar
open Filter Asymptotics
open scoped LSeries.notation ArithmeticFunction.Moebius
open Filter
open MulChar AddChar
open MulChar AddChar
open scoped LSeries.notation ArithmeticFunction.Moebius
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open OAI.DyadicTransfer

theorem OAI.DyadicTransfer.partition_nat (φ : ℝ → ℂ)
    (hsmall : ∀ y : ℝ, y ≤ 1 → φ y = 1)
    (hlarge : ∀ y : ℝ, 2 ≤ y → φ y = 0)
    (n K : ℕ) (hn : 1 ≤ n) (hK : (n : ℝ) ≤ (2 : ℝ) ^ K) :
    (∑ k ∈ Finset.range (K + 1),
      annularCutoff φ ((n : ℝ) / (2 : ℝ) ^ k)) = 1 := by sorry
