-- Prove2me | Theorems.hex_ce.hex_02.Thm_GlobalTheory_CompanionTheory_UnitaryCorrection_antiJ_mul_self
-- name    : GlobalTheory.CompanionTheory.UnitaryCorrection.antiJ_mul_self
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-05T20:16:55.605727+00:00
-- url     : https://prove2.me/theorems/ce02a78a-4134-5bc6-8371-80fb428a44f0
-- title:
--   Unitary Correction: anti J mul self
-- statement:
--   The Unitary Correction construction uses the anti J mul self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsDiagUnit.lean#L69-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsDiagUnit.lean#L69-L78

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmFieldStatement
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_8f.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDiagUnit
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_e4.hex_7a.Thm_GlobalTheory_UnitarySwap_antiJ_mul_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial GlobalTheory.BCT GlobalTheory.UnitaryBC Formalism.UG
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnitaryCorrection
variable {L : Type} [Field L]

theorem GlobalTheory.CompanionTheory.UnitaryCorrection.antiJ_mul_self (n : ℕ) : antiJ L n * antiJ L n = 1 := by sorry
