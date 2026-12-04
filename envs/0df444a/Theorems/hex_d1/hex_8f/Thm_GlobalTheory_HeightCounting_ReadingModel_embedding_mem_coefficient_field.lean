-- Prove2me | Theorems.hex_d1.hex_8f.Thm_GlobalTheory_HeightCounting_ReadingModel_embedding_mem_coefficient_field
-- name    : GlobalTheory.HeightCounting.ReadingModel.embedding_mem_coefficient_field
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:50:01.644489+00:00
-- url     : https://prove2.me/theorems/d18fcc07-5319-53df-bad7-19ba26a961ab
-- title:
--   Reading Model: embedding mem coefficient field
-- statement:
--   The Reading Model construction uses the embedding mem coefficient field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EmbeddingMemCoefficientField.lean#L60-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EmbeddingMemCoefficientField.lean#L60-L71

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
variable {D : D7} {cf : CharFrame D} {b0 b1 : Big D} {Sx : Finset (PlE D.host)} {T : TwR D.LL0 D.nd}

theorem GlobalTheory.HeightCounting.ReadingModel.embedding_mem_coefficient_field (S : RingSpec D cf b0 b1 Sx T) (i : T.Tw) (x : ↥D.LL0) : S.j0 i x ∈ (S.K0 i).1 := by sorry
