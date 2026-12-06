-- Prove2me | Theorems.hex_c6.hex_9f.Thm_GlobalTheory_CompanionTheory_UnitaryCorrection_ordL_congr
-- name    : GlobalTheory.CompanionTheory.UnitaryCorrection.ordL_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T19:56:56.552457+00:00
-- url     : https://prove2.me/theorems/c69fe15a-3974-5e76-9b3e-71291b25d076
-- title:
--   Unitary Correction: ord L congr
-- statement:
--   The Unitary Correction construction uses the ord L congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsDiagUnit.lean#L36-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsDiagUnit.lean#L36-L38

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmFieldStatement
import Definitions.hex_1d.hex_21.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IwahoriProjSurjective
import Definitions.hex_8f.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDiagUnit
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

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
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.CompanionTheory.UnitaryCorrection.ordL_congr {a b : L} (h : Valued.v a = Valued.v b) : ordL a = ordL b := by sorry
