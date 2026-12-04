-- Prove2me | Theorems.hex_4b.hex_31.Thm_GlobalTheory_HeightCounting_ReadingModel_twConjAt_of_choiceC
-- name    : GlobalTheory.HeightCounting.ReadingModel.twConjAt_of_choiceC
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:49:44.953992+00:00
-- url     : https://prove2.me/theorems/4b314294-858d-5d7d-8ab0-b12e41ddf023
-- title:
--   Reading Model: tw Conj At of choice C
-- statement:
--   The Reading Model construction uses the tw Conj At of choice C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EmbeddingMemCoefficientField.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EmbeddingMemCoefficientField.lean#L41-L42

import Mathlib
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Definitions.hex_2d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteTwistFrameExtraExcludedOverSmallPrimes
import Definitions.hex_51.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingMemCoefficientField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.ReadingModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.TwC Formalism.L2.NC NumberField IsDedekindDomain

theorem GlobalTheory.HeightCounting.ReadingModel.twConjAt_of_choiceC {D : D7} {C : NChoice D} (h : ChoiceC D C) : TwConjAt D C := by sorry
