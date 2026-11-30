-- Prove2me | Theorems.hex_6f.hex_22.Thm_Formalism_L2_FormalSeriesBounds_CEqGen_cEq_of
-- name    : Formalism.L2.FormalSeriesBounds.CEqGen.cEq_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:30:07.133949+00:00
-- url     : https://prove2.me/theorems/6f22d18a-1a79-538b-8a33-e9604cd55ea7
-- title:
--   CEq Gen: c Eq of
-- statement:
--   The CEq Gen construction uses the c Eq of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ExponentialPartialDerivatives/SumAtOf.lean#L41-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ExponentialPartialDerivatives/SumAtOf.lean#L41-L116

import Definitions.hex_2d.hex_97.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEqSum2
import Definitions.hex_52.hex_88.Def_Formalism_SharpRestriction_GrowthBounds_ExponentialPartialDerivatives_SumAtOf
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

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
open Formalism.IncomingBounds PartialDerivEval RowTiePCEq RowTiePCEqSum ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
variable {C : Type} [Field C] {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]

theorem Formalism.L2.FormalSeriesBounds.CEqGen.cEq_of {V : VF C} (X : RawChart C d I κ) (H : ∀ g, X.CartHyp V g) (hS : SumAt V X) (hD : DerAt V X) :
    RawChart.CEqSt H := by sorry
