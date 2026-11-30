-- Prove2me | Theorems.hex_a6.hex_74.Thm_Formalism_MainNotions_BridgeLemma_positive_type_notation_eq
-- name    : Formalism.MainNotions.BridgeLemma.positive_type_notation_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T06:03:52.188068+00:00
-- url     : https://prove2.me/theorems/a67406df-bbe2-4edf-b7e6-29edcc4c3f3c
-- title:
--   Bridge Lemma: positive type notation eq
-- statement:
--   The Bridge Lemma construction uses the positive type notation eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L563-L573
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L563-L573

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf

theorem Formalism.MainNotions.BridgeLemma.positive_type_notation_eq (I : AutInst) {e : I.Gf → ℂ} (hp : I.IsPosType e) : Formalism.HermitianLatticeCounting.S7.IsPosType e := by sorry
