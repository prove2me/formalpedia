-- Prove2me | Theorems.hex_54.hex_49.Thm_UpperTheory_GalN_V_Win_of_pow
-- name    : UpperTheory.GalN.V.Win.of_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:24:53.782877+00:00
-- url     : https://prove2.me/theorems/54498c77-705c-4656-88cd-cc2545b5f7d8
-- title:
--   Win: of pow
-- statement:
--   The Win construction uses the of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/SumThree.lean#L112-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/SumThree.lean#L112-L125

import Mathlib
import Definitions.hex_19.hex_21.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_SumThree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalN UpperTheory.GalN.V

theorem UpperTheory.GalN.V.Win.of_pow {p f : ℕ} (hf : 1 ≤ f) {wt : ℝ} {B : Multiset ℂ} (h : Win (p ^ f) wt (B.map (· ^ f))) : Win p wt B := by sorry
