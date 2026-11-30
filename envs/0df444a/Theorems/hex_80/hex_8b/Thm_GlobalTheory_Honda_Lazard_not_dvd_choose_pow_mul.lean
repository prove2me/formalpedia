-- Prove2me | Theorems.hex_80.hex_8b.Thm_GlobalTheory_Honda_Lazard_not_dvd_choose_pow_mul
-- name    : GlobalTheory.Honda.Lazard.not_dvd_choose_pow_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:28:36.6503+00:00
-- url     : https://prove2.me/theorems/808b012d-8f87-55f4-8f3a-8eb5cfd5d27d
-- title:
--   Lazard: not dvd choose pow mul
-- statement:
--   The Lazard construction uses the not dvd choose pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LazardBinomialNormUltrametric.lean#L27-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LazardBinomialNormUltrametric.lean#L27-L41

import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_21.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LazardBinomialNormUltrametric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda
open GlobalTheory GlobalTheory.Honda GlobalTheory.Honda.Lazard

theorem GlobalTheory.Honda.Lazard.not_dvd_choose_pow_mul {l : ℕ} (hp : l.Prime) (m : ℕ) (hm : ¬ l ∣ m) :
    ∀ v : ℕ, ¬ l ∣ (l ^ v * m).choose (l ^ v) := by sorry
