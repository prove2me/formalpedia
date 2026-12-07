-- Prove2me | Theorems.hex_b0.hex_18.Thm_P2M_GlobalTheory_LogResBound_MIntegrable_neg__130cc2bd890b
-- name    : P2M_GlobalTheory_LogResBound_MIntegrable_neg__130cc2bd890b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:28:45.300045+00:00
-- url     : https://prove2.me/theorems/b0183245-4d99-5a61-84b3-901bc733ec76
-- title:
--   P2 M Global Theory Log Res Bound MIntegrable neg  130cc2bd890b: P2 M Global Theory Log Res Bound MIntegrable neg  130cc2bd890b
-- statement:
--   The P2 M Global Theory Log Res Bound MIntegrable neg  130cc2bd890b construction uses the P2 M Global Theory Log Res Bound MIntegrable neg  130cc2bd890b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogResidueChernBoundProjective.lean#L68-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogResidueChernBoundProjective.lean#L68-L72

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

theorem P2M_GlobalTheory_LogResBound_MIntegrable_neg__130cc2bd890b {e : ℕ} {Y : Type} [TopologicalSpace Y] {B : FinHolAtlas e Y} {Φ : Fin e → LocPot Y}
    {f : Y → ℝ} (h : MIntegrable B Φ f) : MIntegrable B Φ (fun y => -f y) := by sorry

alias «GlobalTheory».«LogResBound».«MIntegrable».«neg'» := P2M_GlobalTheory_LogResBound_MIntegrable_neg__130cc2bd890b
