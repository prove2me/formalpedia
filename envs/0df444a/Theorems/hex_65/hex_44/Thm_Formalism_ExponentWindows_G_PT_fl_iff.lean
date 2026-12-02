-- Prove2me | Theorems.hex_65.hex_44.Thm_Formalism_ExponentWindows_G_PT_fl_iff
-- name    : Formalism.ExponentWindows.G.PT.fl_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:40:27.478062+00:00
-- url     : https://prove2.me/theorems/6544c70e-db73-5e4e-83e0-d7be69a14cd5
-- title:
--   PT: fl iff
-- statement:
--   The PT construction uses the fl iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L1066-L1107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L1066-L1107

import Mathlib
import Definitions.hex_0e.hex_8b.Def_Formalism_DistinguishedUnitIdeals_GammaCongruentArcFromStart
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_df.hex_bc.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Partners
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.G
open TensorProduct SlopeTestRemainingChoices
open Formalism.ExponentWindows.G.PT
variable {LL Ks D : Type} [Field LL] [CommRing Ks] [Algebra LL Ks] [AddCommGroup D] [Module LL D]

theorem Formalism.ExponentWindows.G.PT.fl_iff (ε₁ ε₃ : (PowerSeries Ks)ˣ) (a b : ℕ) (f : Amb LL Ks D) :
    (∃ x ∈ Xi Ks (Tw (LL := LL) (D := D) 0),
      HahnSeries.ofPowerSeries ℤ Ks ((ε₁ : PowerSeries Ks) * PowerSeries.X ^ a) • f =
        HahnSeries.ofPowerSeries ℤ Ks ((ε₃ : PowerSeries Ks) * PowerSeries.X ^ b) • x) ↔
      f ∈ Xi Ks (Tw (LL := LL) (D := D) ((b : ℤ) - a)) := by sorry
