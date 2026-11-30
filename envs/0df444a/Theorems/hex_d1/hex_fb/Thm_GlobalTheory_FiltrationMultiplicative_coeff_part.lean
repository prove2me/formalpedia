-- Prove2me | Theorems.hex_d1.hex_fb.Thm_GlobalTheory_FiltrationMultiplicative_coeff_part
-- name    : GlobalTheory.FiltrationMultiplicative.coeff_part
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T16:55:20.495181+00:00
-- url     : https://prove2.me/theorems/d1fb3057-c74b-4477-9a77-49b657a22fe2
-- title:
--   Filtration Multiplicative: coeff part
-- statement:
--   The Filtration Multiplicative construction uses the coeff part property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FiltLePow.lean#L97-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/FiltLePow.lean#L97-L100

import Mathlib
import Definitions.hex_1c.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiltLePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries
open GlobalTheory GlobalTheory.FiltrationMultiplicative
variable {O : Type} [CommRing O] [IsLocalRing O]
open Classical

theorem GlobalTheory.FiltrationMultiplicative.coeff_part {a : ℕ} (f : MvPowerSeries (Fin a) O) (i : Fin a) (q : Fin a →₀ ℕ) :
    coeff q (part f i) =
      if IsFirst (q + Finsupp.single i 1) i then coeff (q + Finsupp.single i 1) f else 0 := by sorry
