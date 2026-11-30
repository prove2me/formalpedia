-- Prove2me | Theorems.hex_ac.hex_4d.Thm_GlobalTheory_HatNF_Den_hats_gI
-- name    : GlobalTheory.HatNF.Den.hats_gI
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:57:25.72931+00:00
-- url     : https://prove2.me/theorems/ac4db95b-7f6d-57be-87ad-7bf080538f62
-- title:
--   Den: hats g I
-- statement:
--   The Den construction uses the hats g I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HatLettersPassDiGIBoundedFactors.lean#L139-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HatLettersPassDiGIBoundedFactors.lean#L139-L195

import Mathlib
import Definitions.hex_8c.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Jets_SameFns
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5d.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HatLettersPassDiGIBoundedFactors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.Den
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open Formalism.FourierDecayAlt.P.RuleGD
variable {A : Type} [Ring A] [StarRing A] [Algebra ℂ A] {r : ℕ} (L : LevelData A r)

theorem GlobalTheory.HatNF.Den.hats_gI (Y : ℂ) : L.Ahat Y * TL.gI L = TL.gI L * L.Ahat (Y - 1) ∧
    L.R0 Y * TL.gI L = TL.gI L * L.R0 (Y - 1) ∧ L.Ahatv Y * TL.gI L = TL.gI L * L.Ahatv (Y + 1) ∧
    L.R0v Y * TL.gI L = TL.gI L * L.R0v (Y + 1) := by sorry
