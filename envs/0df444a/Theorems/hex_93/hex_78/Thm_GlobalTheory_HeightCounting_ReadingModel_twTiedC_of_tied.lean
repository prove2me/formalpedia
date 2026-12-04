-- Prove2me | Theorems.hex_93.hex_78.Thm_GlobalTheory_HeightCounting_ReadingModel_twTiedC_of_tied
-- name    : GlobalTheory.HeightCounting.ReadingModel.twTiedC_of_tied
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:49:48.321488+00:00
-- url     : https://prove2.me/theorems/9378283c-eb0b-5cb2-8cd8-5b19cf1eac1c
-- title:
--   Reading Model: tw Tied C of tied
-- statement:
--   The Reading Model construction uses the tw Tied C of tied property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EmbeddingMemCoefficientField.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EmbeddingMemCoefficientField.lean#L38-L39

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

theorem GlobalTheory.HeightCounting.ReadingModel.twTiedC_of_tied {D : D7} {F : TwFrame D} (T : NTwTied D F) : TwistFrameLowIndexCompatibility D (ofFrame F) (lowPr D) := by sorry
