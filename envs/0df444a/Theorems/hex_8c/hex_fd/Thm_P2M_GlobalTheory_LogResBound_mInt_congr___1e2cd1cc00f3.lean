-- Prove2me | Theorems.hex_8c.hex_fd.Thm_P2M_GlobalTheory_LogResBound_mInt_congr___1e2cd1cc00f3
-- name    : P2M_GlobalTheory_LogResBound_mInt_congr___1e2cd1cc00f3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:28:19.658222+00:00
-- url     : https://prove2.me/theorems/8cfde7dc-57dc-583c-a74b-cfe2468e7930
-- title:
--   P2 M Global Theory Log Res Bound m Int congr   1e2cd1cc00f3: P2 M Global Theory Log Res Bound m Int congr   1e2cd1cc00f3
-- statement:
--   The P2 M Global Theory Log Res Bound m Int congr   1e2cd1cc00f3 construction uses the P2 M Global Theory Log Res Bound m Int congr   1e2cd1cc00f3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogResidueChernBoundProjective.lean#L58-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogResidueChernBoundProjective.lean#L58-L62

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Definitions.hex_84.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackHolomorphicStatement
import Definitions.hex_09.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncPullbackSectionBoundStatement
import Definitions.hex_c8.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySectionPullbackBoundStatement
import Definitions.hex_f4.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySectionPullbackBoundTwoStatement
import Definitions.hex_c7.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogResidueChernBoundProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
open GlobalTheory GlobalTheory.LogResBound
noncomputable section

theorem P2M_GlobalTheory_LogResBound_mInt_congr___1e2cd1cc00f3 {e : ℕ} {Y : Type} [TopologicalSpace Y] (B : FinHolAtlas e Y) (Φ Ψ : Fin e → LocPot Y)
    (h : ∀ i, (Φ i).φ = (Ψ i).φ) (g : Y → ℝ) : mInt B Φ g = mInt B Ψ g := by sorry

alias «GlobalTheory».«LogResBound».«mInt_congr_φ» := P2M_GlobalTheory_LogResBound_mInt_congr___1e2cd1cc00f3
