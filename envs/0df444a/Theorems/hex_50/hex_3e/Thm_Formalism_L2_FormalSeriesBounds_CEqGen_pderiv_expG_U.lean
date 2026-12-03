-- Prove2me | Theorems.hex_50.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_CEqGen_pderiv_expG_U
-- name    : Formalism.L2.FormalSeriesBounds.CEqGen.pderiv_expG_U
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T04:02:30.508848+00:00
-- url     : https://prove2.me/theorems/503eb85a-080b-5b04-b2ea-c14a633cff8a
-- title:
--   CEq Gen: pderiv exp G U
-- statement:
--   The CEq Gen construction uses the pderiv exp G U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ExponentialPartialDerivatives/UnshiftEvalEqSubstRawUnit.lean#L42-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ExponentialPartialDerivatives/UnshiftEvalEqSubstRawUnit.lean#L42-L60

import Definitions.hex_0b.hex_0b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEq2
import Definitions.hex_67.hex_5a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAddCvSelf
import Definitions.hex_52.hex_88.Def_Formalism_SharpRestriction_GrowthBounds_ExponentialPartialDerivatives_SumAtOf
import Definitions.hex_d9.hex_f4.Def_Formalism_SharpRestriction_GrowthBounds_ExponentialPartialDerivatives_UnshiftEvalEqSubstRawUnit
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
open Formalism.L2.FormalSeriesBounds.CEqGen
open Formalism.IncomingBounds PartialDerivEval RowTiePCEq RowTiePCEqSum RowTiePCEqDer ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}
  (Y : FBChart C V O dd) (d : ℕ) {I : Fin 2 → Type} [∀ g, Fintype (I g)] (u : ∀ g, I g → Fin dd → C)

theorem Formalism.L2.FormalSeriesBounds.CEqGen.pderiv_expG_U (hE : ExDerSt Y) (g : Fin 2) (k : I g)
    (j : Fin dd) :
    MvPowerSeries.pderiv C k ((rawU Y d u).expG g j) =
      MvPowerSeries.subst ((rawU Y d u).expG g) (un1 (Y.dF ((rawU Y d u).u g k) j)) := by sorry
