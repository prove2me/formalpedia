-- Prove2me | Theorems.hex_7c.hex_3b.Thm_GlobalTheory_CompanionTheory_LocalUnif_isUnit_iff_valued_eq_one
-- name    : GlobalTheory.CompanionTheory.LocalUnif.isUnit_iff_valued_eq_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:27:18.853952+00:00
-- url     : https://prove2.me/theorems/7c3b15aa-343a-5bb5-9aad-aaebfc16644f
-- title:
--   Local Unif: is Unit iff valued eq one
-- statement:
--   The Local Unif construction uses the is Unit iff valued eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformizerExistence.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformizerExistence.lean#L13-L17

import Mathlib
import Definitions.hex_45.hex_f4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_AlmostGoodOf
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_db.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerExistence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalUnif
open NumberField IsDedekindDomain HeckeCharacterZeroLocus.SiegelWeilU
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))

theorem GlobalTheory.CompanionTheory.LocalUnif.isUnit_iff_valued_eq_one (x : v.adicCompletionIntegers F) :
    IsUnit x ↔ Valued.v (x : v.adicCompletion F) = 1 := by sorry
