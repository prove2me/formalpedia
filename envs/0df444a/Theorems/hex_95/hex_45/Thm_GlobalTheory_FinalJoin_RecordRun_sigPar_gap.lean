-- Prove2me | Theorems.hex_95.hex_45.Thm_GlobalTheory_FinalJoin_RecordRun_sigPar_gap
-- name    : GlobalTheory.FinalJoin.RecordRun.sigPar_gap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T01:49:26.538586+00:00
-- url     : https://prove2.me/theorems/9545a2e8-00c1-5510-8137-0a7cf6061429
-- title:
--   Record Run: sig Par gap
-- statement:
--   The Record Run construction uses the sig Par gap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsPageRunRecord.lean#L138-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/ExistsPageRunRecord.lean#L138-L172

import Mathlib
import Definitions.hex_56.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_ConclOfInputs4
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_25.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_N0LeNs
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_NusOffLevel
import Definitions.hex_38.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DegreeWeightKappaLePageBound
import Definitions.hex_18.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulRowsScaledWeightLeKappaRows
import Definitions.hex_0b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPageRunRecord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinalJoin GlobalTheory.FinalJoin.RecordRun
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj
open Formalism.MainNotions.Gaps.EtaleWeightGaps.Num GlobalTheory.RunJoin GlobalTheory.RunJoin.Inh GlobalTheory.RunJoin.InhAll GlobalTheory.FinalJoin
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} {j : ℕ}

theorem GlobalTheory.FinalJoin.RecordRun.sigPar_gap (P : ParameterChoice' D L) (τ : D.what₂.Tau) {G : ℝ} (g1 : G ≤ LevelStarExponents.h0 L) (g2 : G ≤ (D.s.Del : ℝ))
    (i : ℕ) (hi : i + 1 < D.R.k + D.R.m - 1) :
    G ≤ ((DV.sigPar D τ i : ℚ) : ℝ) - ((DV.sigPar D τ (i + 1) : ℚ) : ℝ) := by sorry
