-- Prove2me | Theorems.hex_b5.hex_0c.Thm_GlobalTheory_CompareIterDegree_weaken_consts
-- name    : GlobalTheory.CompareIterDegree.weaken_consts
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T03:00:50.565885+00:00
-- url     : https://prove2.me/theorems/b50c0a19-9551-5774-b534-fb2922b546ce
-- title:
--   Compare Iter Degree: weaken consts
-- statement:
--   The Compare Iter Degree construction uses the weaken consts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/GapSubsetOfSetBoundIntegral.lean#L415-L420
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/GapSubsetOfSetBoundIntegral.lean#L415-L420

import Mathlib
import Definitions.hex_74.hex_e8.Def_Formalism_FlagUnipotentLattices_UnipotentStabiliserCharacterisation
import Definitions.hex_8b.hex_7b.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_DSFdeg
import Definitions.hex_3e.hex_0f.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_DegreeProportionalWords
import Definitions.hex_aa.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_GapSubsetOfSetBoundIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open scoped ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompareIterDegree
open Formalism.QuantumDeterminants Formalism.HermitianLatticeCounting.ExpansionTerms GlobalTheory.IndefiniteRowSideFullHecke.DegreeProportionalWords

theorem GlobalTheory.CompareIterDegree.weaken_consts {n : ℕ} (hn : 0 < n) :
    1 / (4 * (n : ℝ) ^ 2) ≤ 1 / (n : ℝ) ∧ (n : ℝ) ≤ Real.exp 1 * n := by sorry
