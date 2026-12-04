-- Prove2me | Theorems.hex_c1.hex_dc.Thm_Formalism_L2_GlobalTheoryTheory_FiltrationCocycleLiftCriterion_modEq_of_normOneMod
-- name    : Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion.modEq_of_normOneMod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:21:15.140871+00:00
-- url     : https://prove2.me/theorems/c1dcbe56-8a74-5b2f-8344-1f32648c8f1a
-- title:
--   Filtration Cocycle Lift Criterion: mod Eq of norm One Mod
-- statement:
--   The Filtration Cocycle Lift Criterion construction uses the mod Eq of norm One Mod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL2/ModEqOfNormOneMod.lean#L21-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL2/ModEqOfNormOneMod.lean#L21-L62

import Definitions.hex_ad.hex_83.Def_Formalism_LocalToGlobal_GlobalTheory_GL2_Statement
import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_a8.hex_35.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_EqZeroOfNegEq
import Definitions.hex_1f.hex_8b.Def_Formalism_LocalToGlobal_GlobalTheory_GL2_ModEqOfNormOneMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Formalism.MainNotions.ShortIntervalPrimes NumberField

theorem Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion.modEq_of_normOneMod (D : D7) {M g : ℕ} (h : NormOneMod D M g) : g ≡ 1 [MOD M] := by sorry
