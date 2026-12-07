-- Prove2me | Theorems.hex_bb.hex_93.Thm_GlobalTheory_TwistValBound_proportional
-- name    : GlobalTheory.TwistValBound.proportional
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:22:44.453891+00:00
-- url     : https://prove2.me/theorems/bb93a7df-442e-56c0-88c2-e144f339e837
-- title:
--   Twist Val Bound: proportional
-- statement:
--   The Twist Val Bound construction uses the proportional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedThetaValueValuationLeDivSq.lean#L30-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedThetaValueValuationLeDivSq.lean#L30-L45

import Mathlib
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SizeAt
import Definitions.hex_a8.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TieTest
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_ea.hex_c6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ToricSymbols
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_0f.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NuHTwisted
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsNormSubEqOne
import Definitions.hex_ff.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedThetaValueValuationLeDivSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.SqTop NumberField IsDedekindDomain
open GlobalTheory.FunObj.SqNum (nuH halfRank IsTor)
open GlobalTheory.CMVal GlobalTheory.HeckeGal
noncomputable section
open GlobalTheory GlobalTheory.TwistValBound
variable {K L : Type} [Field K] [Field L]

theorem GlobalTheory.TwistValBound.proportional (f : K →+* L) (v : K → ℤ) (v' : L → ℤ)
    (hv : ∀ x y, x ≠ 0 → y ≠ 0 → v (x * y) = v x + v y)
    (hv' : ∀ x y, x ≠ 0 → y ≠ 0 → v' (x * y) = v' x + v' y)
    (h : ∀ x, x ≠ 0 → 0 ≤ v x → 0 ≤ v' (f x)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    v' (f x) * v y = v x * v' (f y) := by sorry
