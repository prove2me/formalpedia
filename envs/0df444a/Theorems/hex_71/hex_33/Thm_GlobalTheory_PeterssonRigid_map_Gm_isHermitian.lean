-- Prove2me | Theorems.hex_71.hex_33.Thm_GlobalTheory_PeterssonRigid_map_Gm_isHermitian
-- name    : GlobalTheory.PeterssonRigid.map_Gm_isHermitian
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:02:45.283995+00:00
-- url     : https://prove2.me/theorems/71334002-7e31-5a18-b206-2302debbcd79
-- title:
--   Petersson Rigid: map Gm is Hermitian
-- statement:
--   The Petersson Rigid construction uses the map Gm is Hermitian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/UnitFrameRealUnitaryOrbitGramRigid.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/UnitFrameRealUnitaryOrbitGramRigid.lean#L39-L42

import Mathlib
import Definitions.hex_aa.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProbabilityMeasureAutQuotientNormalized
import Definitions.hex_6e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsometryApplyEqOfFormSubNeZero
import Definitions.hex_eb.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnitFrameRealUnitaryOrbitGramRigid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MeasureTheory Topology Matrix NumberField ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHaarVolume
open scoped ENNReal
open GlobalTheory GlobalTheory.PeterssonRigid
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.PeterssonRigid.map_Gm_isHermitian {r : ℕ} (X : Data E r) (τ : E →+* ℂ) : (X.Gm.map τ).IsHermitian := by sorry
