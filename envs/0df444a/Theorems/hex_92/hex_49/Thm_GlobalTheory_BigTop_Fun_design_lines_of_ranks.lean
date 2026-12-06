-- Prove2me | Theorems.hex_92.hex_49.Thm_GlobalTheory_BigTop_Fun_design_lines_of_ranks
-- name    : GlobalTheory.BigTop.Fun.design_lines_of_ranks
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:03:51.615704+00:00
-- url     : https://prove2.me/theorems/92495aae-4b96-529f-84a8-135a0e60c910
-- title:
--   Fun: design lines of ranks
-- statement:
--   The Fun construction uses the design lines of ranks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamifiedSumsFifthEstimate.lean#L94-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RamifiedSumsFifthEstimate.lean#L94-L138

import Mathlib
import Definitions.hex_b7.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistedPlaceChoiceLiesOverPair
import Definitions.hex_54.hex_8a.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_TreeLeafParameterArithmeticOfBounds
import Definitions.hex_c0.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RamifiedSumsFifthEstimate
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions NumberField Formalism.L2.Indef Formalism.L2.Indef.Tree GlobalTheory.BigTop GlobalTheory.BigTop.Fun
noncomputable section
open GlobalTheory GlobalTheory.BigTop GlobalTheory.BigTop.Fun
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.BigTop.Fun.design_lines_of_ranks (x eps B : ℝ) (c k m f t : ℕ) (hx : 20480 ≤ x) (heps : eps ≤ 1)
    (hm : 2 ≤ m) (hmf : m ≤ f) (hfk : f ≤ k) (hkt : k + m + 4 ≤ t)
    (ht : (t : ℝ) ≤ x ^ c) (hto : x ^ 377 ≤ (t : ℝ)) (hk : (k : ℝ) ≤ 2 * x ^ (9 / 2 + 10 * eps))
    (hB : 25 * x ^ (6 * c) ≤ B) :
    (m : ℝ) * f * (((k + m * (t + (k + m + 5) + 1) : ℕ) : ℝ)) ^ 2 ≤ B ∧
      80 * ((k : ℝ) + m - 1) ^ 4 ≤ (((k + m * (t + (k + m + 5) + 1) : ℕ) : ℝ)) := by sorry
