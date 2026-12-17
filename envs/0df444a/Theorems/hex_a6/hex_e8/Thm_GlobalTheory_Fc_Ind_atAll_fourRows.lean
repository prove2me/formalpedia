-- Prove2me | Theorems.hex_a6.hex_e8.Thm_GlobalTheory_Fc_Ind_atAll_fourRows
-- name    : GlobalTheory.Fc.Ind.atAll_fourRows
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:21:53.592403+00:00
-- url     : https://prove2.me/theorems/a6e8efaa-c9f5-5bc7-96e6-72f8f6b69784
-- title:
--   Ind: at All four Rows
-- statement:
--   The Ind construction uses the at All four Rows property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RepresentationInputsAllParts.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RepresentationInputsAllParts.lean#L21-L30

import Mathlib
import Definitions.hex_55.hex_51.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BaseRankDimension
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_93.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteScaleThetaEqualityStatement
import Definitions.hex_03.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteScaleThetaSumStatement
import Definitions.hex_4f.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteScaleThetaBoundRightStatement
import Definitions.hex_bb.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndefiniteScaleThetaIdentityStatement
import Definitions.hex_af.hex_6d.Def_Formalism_LocalRingCardinality_NFLeTwoMulTSq
import Definitions.hex_74.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RepresentationInputsAllParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Fc GlobalTheory.Fc.Ind
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.Ind
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.Fc.Ind.atAll_fourRows : GlobalTheory.Published.DiscreteSeriesCover → GlobalTheory.Published.HarishChandraModules → GlobalTheory.Published.CuspRapidDecay →
    GlobalTheory.Published.CasselmanWallach → ∀ (𝒜 : FamClass) (σ : RawSel Part 𝒜),
      AtAll PFire 𝒜 σ ∧ AtAll PRB 𝒜 σ ∧ AtAll PThR 𝒜 σ ∧ AtAll PFrames 𝒜 σ := by sorry
