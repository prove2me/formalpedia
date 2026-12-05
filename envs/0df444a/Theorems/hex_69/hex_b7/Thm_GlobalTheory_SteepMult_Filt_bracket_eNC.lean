-- Prove2me | Theorems.hex_69.hex_b7.Thm_GlobalTheory_SteepMult_Filt_bracket_eNC
-- name    : GlobalTheory.SteepMult.Filt.bracket_eNC
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:20:10.331495+00:00
-- url     : https://prove2.me/theorems/69b73d2e-21fc-5782-9887-8f039b718a44
-- title:
--   Filt: bracket e NC
-- statement:
--   The Filt construction uses the bracket e NC property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationStableAndIncreasing.lean#L22-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiltrationStableAndIncreasing.lean#L22-L51

import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_13.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationStableAndIncreasing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
noncomputable section
open GlobalTheory GlobalTheory.SteepMult GlobalTheory.SteepMult.Filt
variable {R S : ℕ}

theorem GlobalTheory.SteepMult.Filt.bracket_eNC {Z : Mat R S} (hZ : IsKC Z) (x : NC R S) :
    Z * eNC x - eNC x * Z = ∑ y, adP Z y x • eNC y := by sorry
