-- Prove2me | Theorems.hex_9f.hex_6a.Thm_Formalism_L2_FormalSeriesBounds_SelfConjDifferentials_subst_add_logarithm_additive
-- name    : Formalism.L2.FormalSeriesBounds.SelfConjDifferentials.subst_add_logarithm_additive
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:23:01.667381+00:00
-- url     : https://prove2.me/theorems/9f6a9dca-1f89-53af-9cef-41dba8026d57
-- title:
--   Self Conj Differentials: subst add logarithm additive
-- statement:
--   The Self Conj Differentials construction uses the subst add logarithm additive property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ConstantCoeffUnshiftLogarithm.lean#L45-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ConstantCoeffUnshiftLogarithm.lean#L45-L56

import Definitions.hex_5e.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_MixedCoefficientClosed
import Definitions.hex_fa.hex_6c.Def_Formalism_LocalToGlobal_CharacterGerms_FirstPartialLawAtPoints
import Definitions.hex_b9.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_ConstantCoeffUnshiftLogarithm
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst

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

theorem Formalism.L2.FormalSeriesBounds.SelfConjDifferentials.subst_add_logarithm_additive (Y : FBChart C V O dd) {τ : Type} (a b : Fin dd → MvPowerSeries τ C)
    (ha : ∀ j, MvPowerSeries.constantCoeff (a j) = 0) (hb : ∀ j, MvPowerSeries.constantCoeff (b j) = 0)
    (i : Fin dd) :
    MvPowerSeries.subst (VP.addAt Y a b) (un1 (Y.lg i)) =
      MvPowerSeries.subst a (un1 (Y.lg i)) + MvPowerSeries.subst b (un1 (Y.lg i)) := by sorry
