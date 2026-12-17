-- Prove2me | Theorems.hex_7b.hex_0b.Thm_GlobalTheory_T_exists_prime_not_mem_ringKrullDim_quotient_eq_one
-- name    : GlobalTheory.T.exists_prime_not_mem_ringKrullDim_quotient_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:35:30.319946+00:00
-- url     : https://prove2.me/theorems/7b0b0026-42c0-51c5-914b-74bd54ed8bf0
-- title:
--   T: exists prime not mem ring Krull Dim quotient eq one
-- statement:
--   The T construction uses the exists prime not mem ring Krull Dim quotient eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimeNotMemRingKrullDimQuotientEqOneStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimeNotMemRingKrullDimQuotientEqOneStatement.lean#L12-L13

import Mathlib
import Definitions.hex_c1.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeNotMemRingKrullDimQuotientEqOne
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_16.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeNotMemRingKrullDimQuotientEqOneStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_prime_not_mem_ringKrullDim_quotient_eq_one : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] (h : R), h ≠ 0 → h ∈ IsLocalRing.maximalIdeal R → ∃ q : Ideal R, q.IsPrime ∧ h ∉ q ∧ ringKrullDim (R ⧸ q) = 1 := by sorry
