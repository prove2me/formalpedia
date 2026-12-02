-- Prove2me | Theorems.hex_c3.hex_1a.Thm_Formalism_ExponentWindows_G_PT_tp_smul_tw
-- name    : Formalism.ExponentWindows.G.PT.tp_smul_tw
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:40:25.808284+00:00
-- url     : https://prove2.me/theorems/c31a47fd-9da2-550f-8854-0033271f37a6
-- title:
--   PT: tp smul tw
-- statement:
--   The PT construction uses the tp smul tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L1022-L1032
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L1022-L1032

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

theorem Formalism.ExponentWindows.G.PT.tp_smul_tw (k : ℕ) (w : PowerSeries Ks) (m : ℤ) {f : Amb LL Ks D}
    (hf : f ∈ Xi Ks (Tw (LL := LL) (D := D) m)) :
    HahnSeries.ofPowerSeries ℤ Ks (PowerSeries.X ^ k * w) • f ∈
      Xi Ks (Tw (LL := LL) (D := D) (m + k)) := by sorry
