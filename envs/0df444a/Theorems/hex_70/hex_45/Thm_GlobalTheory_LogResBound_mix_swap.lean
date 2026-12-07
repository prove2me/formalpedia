-- Prove2me | Theorems.hex_70.hex_45.Thm_GlobalTheory_LogResBound_mix_swap
-- name    : GlobalTheory.LogResBound.mix_swap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:46:43.474838+00:00
-- url     : https://prove2.me/theorems/704507d4-6aa7-5bb0-aaa6-43a46a062956
-- title:
--   Log Res Bound: mix swap
-- statement:
--   The Log Res Bound construction uses the mix swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogResidueChernBoundProjective.lean#L92-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogResidueChernBoundProjective.lean#L92-L99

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

theorem GlobalTheory.LogResBound.mix_swap {β : Type} (P Q : β) (n i : ℕ) (hi : i < n + 1) :
    ((fun k : Fin (n + 1) => if (k : ℕ) < i + 1 then P else Q) ∘ Equiv.swap (0 : Fin (n + 1)) ⟨i, hi⟩ =
       Fin.cons P (fun k : Fin n => if (k : ℕ) + 1 ≤ i then P else Q)) ∧
    ((fun k : Fin (n + 1) => if (k : ℕ) < i then P else Q) ∘ Equiv.swap (0 : Fin (n + 1)) ⟨i, hi⟩ =
       Fin.cons Q (fun k : Fin n => if (k : ℕ) + 1 ≤ i then P else Q)) := by sorry
