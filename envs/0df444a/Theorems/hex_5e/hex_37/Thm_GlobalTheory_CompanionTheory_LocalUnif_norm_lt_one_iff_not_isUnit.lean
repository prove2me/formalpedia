-- Prove2me | Theorems.hex_5e.hex_37.Thm_GlobalTheory_CompanionTheory_LocalUnif_norm_lt_one_iff_not_isUnit
-- name    : GlobalTheory.CompanionTheory.LocalUnif.norm_lt_one_iff_not_isUnit
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:26:35.576197+00:00
-- url     : https://prove2.me/theorems/5e375640-2896-52f0-88b4-00d151902a0f
-- title:
--   Local Unif: norm lt one iff not is Unit
-- statement:
--   The Local Unif construction uses the norm lt one iff not is Unit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformizerExistence.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformizerExistence.lean#L19-L23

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

theorem GlobalTheory.CompanionTheory.LocalUnif.norm_lt_one_iff_not_isUnit (x : v.adicCompletionIntegers F) :
    ‖(x : v.adicCompletion F)‖ < 1 ↔ ¬ IsUnit x := by sorry
