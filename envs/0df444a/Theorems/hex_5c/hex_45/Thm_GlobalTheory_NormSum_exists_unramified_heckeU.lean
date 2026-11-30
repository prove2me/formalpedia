-- Prove2me | Theorems.hex_5c.hex_45.Thm_GlobalTheory_NormSum_exists_unramified_heckeU
-- name    : GlobalTheory.NormSum.exists_unramified_heckeU
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:03:56.141265+00:00
-- url     : https://prove2.me/theorems/5c451e07-f57b-57ac-abf1-ff62fe7d9ebc
-- title:
--   Norm Sum: exists unramified hecke U
-- statement:
--   The Norm Sum construction uses the exists unramified hecke U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsUnitaryExtension.lean#L134-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsUnitaryExtension.lean#L134-L167

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_08.hex_92.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsGlob
import Definitions.hex_3b.hex_a3.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsDual
import Definitions.hex_31.hex_9c.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_MuCardLeTwo
import Definitions.hex_aa.hex_5a.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CardTrivialFirstComponent
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_0a.hex_3b.Def_Development_AutomorphicArithmetic_WeightCongruences_IsRootOfIntegral
import Definitions.hex_f1.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory.NormSum.UnramHecke

theorem GlobalTheory.NormSum.exists_unramified_heckeU : ∀ (D : D7) (N : ℕ) (c : ℤ), Even N → ∃ χ : HeckeU D N, (∀ τ, χ.n τ = 2 * c) ∧ ∀ u, IntU D u → χ.f u = 1 := by sorry
