-- Prove2me | Theorems.hex_d3.hex_58.Thm_Formalism_ExponentWindows_E_S1_gamR_mem
-- name    : Formalism.ExponentWindows.E.S1.gamR_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T20:31:34.43516+00:00
-- url     : https://prove2.me/theorems/d3587195-fd48-4501-ab69-01a55302cdf6
-- title:
--   S1: gam R mem
-- statement:
--   The S1 construction uses the gam R mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L173-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/SplittingOfPositiveLevel.lean#L173-L196

import Mathlib
import Definitions.hex_d2.hex_3b.Def_Formalism_DistinguishedUnitIdeals_StatementE
import Definitions.hex_bb.hex_16.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_SplittingOfPositiveLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E
open PowerSeries
open Formalism.ExponentWindows.E.S1
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V : Type} [AddCommGroup V]
  [Module (PowerSeries O) V]
variable (L : Lat B n V)

theorem Formalism.ExponentWindows.E.S1.gamR_mem {Cu : Cuts n} {j M g sig : ℕ} (hB : B.Good j M g) (hL : L.Good Cu j M g sig)
    {c : ZMod n} (hc : c ∈ Cu.cuts) {z τ : V} (hz : z ∈ sm X (L.N c))
    (hτ : L.IsTr c j M g sig z τ) :
    B.lc ^ sig • L.phiIt c j z - (L.γ (c + (j : ZMod n)) τ - τ)
      ∈ sm (X ^ M) (L.N (c + (j : ZMod n))) := by sorry
