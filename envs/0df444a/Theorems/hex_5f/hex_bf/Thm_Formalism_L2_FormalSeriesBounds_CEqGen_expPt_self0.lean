-- Prove2me | Theorems.hex_5f.hex_bf.Thm_Formalism_L2_FormalSeriesBounds_CEqGen_expPt_self0
-- name    : Formalism.L2.FormalSeriesBounds.CEqGen.expPt_self0
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T04:03:26.158016+00:00
-- url     : https://prove2.me/theorems/5fbf4e32-cd6d-5749-a38b-4d68aa9665bf
-- title:
--   CEq Gen: exp Pt self0
-- statement:
--   The CEq Gen construction uses the exp Pt self0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ExponentialPartialDerivatives.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ExponentialPartialDerivatives.lean#L33-L35

import Definitions.hex_d9.hex_f4.Def_Formalism_SharpRestriction_GrowthBounds_ExponentialPartialDerivatives_UnshiftEvalEqSubstRawUnit
import Definitions.hex_6c.hex_9e.Def_Formalism_SharpRestriction_GrowthBounds_ExponentialPartialDerivatives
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
  (Y : FBChart C V O dd) {d : ℕ} {I0 : Type} [Fintype I0] (p : SelfData Y d I0)

theorem Formalism.L2.FormalSeriesBounds.CEqGen.expPt_self0 (q : Fin 2 × (Fin 2 × Fin dd)) :
    MvPowerSeries.constantCoeff ((Y.rawSelf p).expPt q.1 q.2) = 0 := by sorry
