-- Prove2me | Theorems.hex_a0.hex_63.Thm_GlobalTheory_KummerEisensteinGalois_ChSum_unit_of_not_dvd
-- name    : GlobalTheory.KummerEisensteinGalois.ChSum.unit_of_not_dvd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:46:38.170035+00:00
-- url     : https://prove2.me/theorems/a06337df-4bb5-4b3b-adeb-d298d7e79179
-- title:
--   Ch Sum: unit of not dvd
-- statement:
--   The Ch Sum construction uses the unit of not dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimitiveCharDoubleSumPrimePowEval.lean#L64-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PrimitiveCharDoubleSumPrimePowEval.lean#L64-L74

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_ca.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveCharDoubleSumPrimePowEval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KummerEisensteinGalois Finset
open GlobalTheory GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.ChSum

theorem GlobalTheory.KummerEisensteinGalois.ChSum.unit_of_not_dvd (p m : ℕ) (hp : p.Prime) (n : ℤ) (h : ¬ (p : ℤ) ∣ n) :
    ∃ w : ZMod (p ^ m), (n : ZMod (p ^ m)) * w = 1 := by sorry
