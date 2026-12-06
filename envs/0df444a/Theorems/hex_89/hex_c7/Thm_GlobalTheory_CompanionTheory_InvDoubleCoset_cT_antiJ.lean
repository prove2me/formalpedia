-- Prove2me | Theorems.hex_89.hex_c7.Thm_GlobalTheory_CompanionTheory_InvDoubleCoset_cT_antiJ
-- name    : GlobalTheory.CompanionTheory.InvDoubleCoset.cT_antiJ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T21:22:27.175652+00:00
-- url     : https://prove2.me/theorems/89c7dcd9-4346-542c-988c-a0ee4ff62c57
-- title:
--   Inv Double Coset: c T anti J
-- statement:
--   The Inv Double Coset construction uses the c T anti J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InverseDoubleCosetNonsplit.lean#L25-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/InverseDoubleCosetNonsplit.lean#L25-L30

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_d6.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CommutativeHeckeActsByScalarOnFixedVectors
import Definitions.hex_3f.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CayleyRuleOfBiInvariantVacuumCoefficient
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmFieldStatement
import Definitions.hex_ff.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFacts
import Definitions.hex_bd.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InverseDoubleCosetNonsplit
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG GlobalTheory.PRep
open GlobalTheory.CuspRep Formalism.BasicNotions
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.InvDoubleCoset
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}

theorem GlobalTheory.CompanionTheory.InvDoubleCoset.cT_antiJ (σ : L →+* L) : cT σ (antiJ L n) = antiJ L n := by sorry
