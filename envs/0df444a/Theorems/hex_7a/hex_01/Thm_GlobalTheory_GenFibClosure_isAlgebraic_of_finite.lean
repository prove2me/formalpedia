-- Prove2me | Theorems.hex_7a.hex_01.Thm_GlobalTheory_GenFibClosure_isAlgebraic_of_finite
-- name    : GlobalTheory.GenFibClosure.isAlgebraic_of_finite
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:49:42.928077+00:00
-- url     : https://prove2.me/theorems/7a01a8f4-605a-5f8d-89c9-83064e6e3630
-- title:
--   Gen Fib Closure: is Algebraic of finite
-- statement:
--   The Gen Fib Closure construction uses the is Algebraic of finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteGenericFibreClosureInterResidueCharFibre.lean#L32-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteGenericFibreClosureInterResidueCharFibre.lean#L32-L55

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_80.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingKrullDimQuotientLeOfMinimalPrimes
import Definitions.hex_06.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteGenericFibreClosureInterResidueCharFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSAmp
open scoped TensorProduct
open GlobalTheory GlobalTheory.GenFibClosure

theorem GlobalTheory.GenFibClosure.isAlgebraic_of_finite (B : Type) [CommRing B] [IsDomain B] [CharZero B] [Algebra.FiniteType ℤ B]
    (h : {Q : PrimeSpectrum B | ∀ n : ℕ, n ≠ 0 → (n : B) ∉ Q.asIdeal}.Finite) : Algebra.IsAlgebraic ℤ B := by sorry
