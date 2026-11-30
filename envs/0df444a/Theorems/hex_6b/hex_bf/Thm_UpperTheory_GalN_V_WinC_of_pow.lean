-- Prove2me | Theorems.hex_6b.hex_bf.Thm_UpperTheory_GalN_V_WinC_of_pow
-- name    : UpperTheory.GalN.V.WinC.of_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:07:33.265911+00:00
-- url     : https://prove2.me/theorems/6bbf43b5-c3f6-457e-a2c6-582a9d6eb05f
-- title:
--   Win C: of pow
-- statement:
--   The Win C construction uses the of pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/SumThree.lean#L47-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/AdmissibleResidues/SumThree.lean#L47-L58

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

theorem UpperTheory.GalN.V.WinC.of_pow {c s : ℝ} {B : Multiset ℂ} {f : ℕ} (hf : 1 ≤ f) (hc : 0 ≤ c) (hs : 0 ≤ s)
    (h : WinC (c ^ f) (s ^ f) (B.map (· ^ f))) : WinC c s B := by sorry
