-- Prove2me | Theorems.hex_6b.hex_eb.Thm_GlobalTheory_FockAlg_Model_intw_vac
-- name    : GlobalTheory.FockAlg.Model.intw_vac
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:29:42.788524+00:00
-- url     : https://prove2.me/theorems/6beb4435-3b85-59c3-87f5-ffc4be2745d7
-- title:
--   Model: intw vac
-- statement:
--   The Model construction uses the intw vac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HarmonicAllOfCompact.lean#L162-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HarmonicAllOfCompact.lean#L162-L189

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_b5.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HarmonicAllOfCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockAlg GlobalTheory.FockAlg.Model
open Formalism.BasicNotions.TH MvPolynomial

theorem GlobalTheory.FockAlg.Model.intw_vac : Intw (charMod 1 0 (1 / 2)) (charMod 1 0 (1 / 2)) vac ∧ vac ≠ 0 := by sorry
