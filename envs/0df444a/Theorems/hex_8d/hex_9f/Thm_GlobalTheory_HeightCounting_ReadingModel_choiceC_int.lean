-- Prove2me | Theorems.hex_8d.hex_9f.Thm_GlobalTheory_HeightCounting_ReadingModel_choiceC_int
-- name    : GlobalTheory.HeightCounting.ReadingModel.choiceC_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:50:00.135515+00:00
-- url     : https://prove2.me/theorems/8d9f8bab-4518-569e-a9bd-f249f013bd72
-- title:
--   Reading Model: choice C int
-- statement:
--   The Reading Model construction uses the choice C int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EmbeddingMemCoefficientField.lean#L44-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/EmbeddingMemCoefficientField.lean#L44-L49

import Mathlib
import Definitions.hex_e1.hex_cc.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_WittCoreInclusionMulVecMemLatticeCompletionAtPla
import Definitions.hex_2d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteTwistFrameExtraExcludedOverSmallPrimes
import Definitions.hex_51.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EmbeddingMemCoefficientField
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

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

theorem GlobalTheory.HeightCounting.ReadingModel.choiceC_int {D : D7} {C : NChoice D} (h : ChoiceC D C) (w : D.what₂.places.Pl) (hw : TwistedAt D w) (x : D.LL0) :
    (if C.sd w then D.ntw.emb0 (C.twI w) x else D.ntw.emb0b (C.twI w) x) ∈
        (algebraMap (D.ntw.O0 (C.twI w)) (FractionRing (D.ntw.O0 (C.twI w)))).range ↔
      fracOe D C w (if C.sd w then D.ntw.emb0 (C.twI w) x else D.ntw.emb0b (C.twI w) x) ∈
        (algebraMap (C.Oe w) (FractionRing (C.Oe w))).range := by sorry
