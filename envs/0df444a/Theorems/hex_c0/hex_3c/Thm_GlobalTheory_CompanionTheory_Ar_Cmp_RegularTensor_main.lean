-- Prove2me | Theorems.hex_c0.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_RegularTensor_main
-- name    : GlobalTheory.CompanionTheory.Ar.Cmp.RegularTensor.main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T04:10:12.47548+00:00
-- url     : https://prove2.me/theorems/c03cad5b-cc08-4869-b09d-395796f9f981
-- title:
--   Regular Tensor: main
-- statement:
--   The Regular Tensor construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/NatDegreeMinpolyEqOfClosed.lean#L33-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/NatDegreeMinpolyEqOfClosed.lean#L33-L58

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_NatDegreeMinpolyEqOfClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Filter Topology
open scoped Pointwise ENNReal TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.RegularTensor
open Polynomial

theorem GlobalTheory.CompanionTheory.Ar.Cmp.RegularTensor.main : ∀ (k Ω L : Type) [Field k] [CharZero k] [Field Ω] [Field L] [Algebra k Ω] [Algebra k L] [FiniteDimensional k L], (∀ x : Ω, IsAlgebraic k x → x ∈ Set.range (algebraMap k Ω)) → IsField (TensorProduct k Ω L) := by sorry
