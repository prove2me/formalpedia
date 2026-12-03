-- Prove2me | Theorems.hex_66.hex_29.Thm_Formalism_L2_FormalSeriesBounds_CEqGen_rawU_sg
-- name    : Formalism.L2.FormalSeriesBounds.CEqGen.rawU_sg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T04:02:25.071202+00:00
-- url     : https://prove2.me/theorems/66295cf1-c6cf-5d7e-b586-15ccf31eee3d
-- title:
--   CEq Gen: raw U sg
-- statement:
--   The CEq Gen construction uses the raw U sg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ExponentialPartialDerivatives/UnshiftEvalEqSubstRawUnit.lean#L30-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ExponentialPartialDerivatives/UnshiftEvalEqSubstRawUnit.lean#L30-L30

import Definitions.hex_0b.hex_0b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePCEq2
import Definitions.hex_67.hex_5a.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePAddCvSelf
import Definitions.hex_52.hex_88.Def_Formalism_SharpRestriction_GrowthBounds_ExponentialPartialDerivatives_SumAtOf
import Definitions.hex_d9.hex_f4.Def_Formalism_SharpRestriction_GrowthBounds_ExponentialPartialDerivatives_UnshiftEvalEqSubstRawUnit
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

theorem Formalism.L2.FormalSeriesBounds.CEqGen.rawU_sg (v : Fin dd → C) : (rawU Y d u).sg v = un1 (Y.sgP v) := by sorry
