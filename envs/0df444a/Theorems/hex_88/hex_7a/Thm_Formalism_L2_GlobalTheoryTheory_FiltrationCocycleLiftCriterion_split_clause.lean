-- Prove2me | Theorems.hex_88.hex_7a.Thm_Formalism_L2_GlobalTheoryTheory_FiltrationCocycleLiftCriterion_split_clause
-- name    : Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion.split_clause
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T18:27:54.684443+00:00
-- url     : https://prove2.me/theorems/887a215b-3cca-5e8d-9e23-f98315271ccb
-- title:
--   Filtration Cocycle Lift Criterion: split clause
-- statement:
--   The Filtration Cocycle Lift Criterion construction uses the split clause property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL2/ModEqOfNormOneMod.lean#L64-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL2/ModEqOfNormOneMod.lean#L64-L66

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

theorem Formalism.L2.GlobalTheoryTheory.FiltrationCocycleLiftCriterion.split_clause (D : D7) (hC : CycSplit) :
    ∀ g : ℕ, g.Prime → NormOneMod D (NE D) g → g ≡ 1 [MOD NE D] ∧ SplitsCompletely D g := by sorry
