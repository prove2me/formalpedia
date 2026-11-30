-- Prove2me | Theorems.hex_d3.hex_d6.Thm_Formalism_ExponentWindows_G_PT_unit_smul_mem
-- name    : Formalism.ExponentWindows.G.PT.unit_smul_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T05:03:31.137043+00:00
-- url     : https://prove2.me/theorems/d3d607b2-3271-440a-85a4-57f56048f2e0
-- title:
--   PT: unit smul mem
-- statement:
--   The PT construction uses the unit smul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L1060-L1064
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/Partners.lean#L1060-L1064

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

theorem Formalism.ExponentWindows.G.PT.unit_smul_mem {X : ℤ → Submodule LL D} (hX : Monotone X) {a : PowerSeries Ks} (ha : IsUnit a)
    {f : Amb LL Ks D} (h : HahnSeries.ofPowerSeries ℤ Ks a • f ∈ Xi Ks X) : f ∈ Xi Ks X := by sorry
