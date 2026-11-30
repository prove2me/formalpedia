-- Prove2me | Theorems.hex_b6.hex_1b.Thm_Formalism_L2_FormalSeriesBounds_SelfConjDifferentials_col_right
-- name    : Formalism.L2.FormalSeriesBounds.SelfConjDifferentials.col_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:22:56.024875+00:00
-- url     : https://prove2.me/theorems/b61b5f00-cef3-5caf-87d8-133059efa9f7
-- title:
--   Self Conj Differentials: col right
-- statement:
--   The Self Conj Differentials construction uses the col right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ConstantCoeffUnshiftLogarithm.lean#L138-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ConstantCoeffUnshiftLogarithm.lean#L138-L163

import Definitions.hex_5e.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_MixedCoefficientClosed
import Definitions.hex_fa.hex_6c.Def_Formalism_LocalToGlobal_CharacterGerms_FirstPartialLawAtPoints
import Definitions.hex_b9.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_ConstantCoeffUnshiftLogarithm
import Theorems.hex_bb.hex_3a.Thm_Formalism_L2_FormalSeriesBounds_EqOn_mvExp
import Theorems.hex_e3.hex_84.Thm_Formalism_L2_FormalSeriesBounds_VP_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.SelfConjDifferentials
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.SelfConjDifferentials.col_right (Y : FBChart C V O dd) {τ : Type} (n : ℕ) (a : ℕ → Fin dd → MvPowerSeries τ C)
    {s c : Fin dd → MvPowerSeries τ C} (ha : ∀ k, VP.GoodPt V (a k)) (hs : VP.GoodPt V s) (hc : VP.GoodPt V c)
    (hsum : s = VP.sumL Y ((List.range n).map a)) :
    IntS V (mvExp (∑ k ∈ Finset.range n, VP.hAt Y c (a k) - VP.hAt Y c s)) ∧
      MvPowerSeries.constantCoeff (∑ k ∈ Finset.range n, VP.hAt Y c (a k) - VP.hAt Y c s) = 0 := by sorry
