-- Prove2me | Theorems.hex_59.hex_bc.Thm_GlobalTheory_Honda_Lazard_norm_natCast_eq_one_of_not_dvd
-- name    : GlobalTheory.Honda.Lazard.norm_natCast_eq_one_of_not_dvd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:14:53.956329+00:00
-- url     : https://prove2.me/theorems/59bc0b51-7a87-5228-9ab3-74208879307a
-- title:
--   Lazard: norm nat Cast eq one of not dvd
-- statement:
--   The Lazard construction uses the norm nat Cast eq one of not dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LazardBinomialNormUltrametric.lean#L6-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LazardBinomialNormUltrametric.lean#L6-L25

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

theorem GlobalTheory.Honda.Lazard.norm_natCast_eq_one_of_not_dvd {K : Type} [NormedField K] [IsUltrametricDist K] {l m : ℕ}
    (hp : l.Prime) (hl : ‖(l : K)‖ < 1) (hm : ¬ l ∣ m) : ‖(m : K)‖ = 1 := by sorry
