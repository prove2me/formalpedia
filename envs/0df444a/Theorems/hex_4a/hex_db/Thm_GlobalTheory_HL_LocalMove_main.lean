-- Prove2me | Theorems.hex_4a.hex_db.Thm_GlobalTheory_HL_LocalMove_main
-- name    : GlobalTheory.HL.LocalMove.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:57:39.023606+00:00
-- url     : https://prove2.me/theorems/4adb79b8-a7e6-5ae4-a826-82e29b401a69
-- title:
--   Local Move: main
-- statement:
--   The Local Move construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryComplementMovesLocalTermsWithData.lean#L17-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryComplementMovesLocalTermsWithData.lean#L17-L83

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_5b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GgNone
import Definitions.hex_b2.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramesComplementUnitaryActsOnTerms
import Definitions.hex_3c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NotField
import Definitions.hex_40.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SpanToZero
import Definitions.hex_00.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairCoordinatesTransportUnitaryMass
import Definitions.hex_9a.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramePairCoordinatesTransportInnerData
import Definitions.hex_3c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermOverFrameCoordinates
import Definitions.hex_30.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryComplementMovesLocalTermsWithData
import Theorems.hex_72.hex_a0.Thm_GlobalTheory_FrameBasic_main
import Theorems.hex_c5.hex_55.Thm_GlobalTheory_HL_ComplAct_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc
open scoped Pointwise ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.LocalMove

theorem GlobalTheory.HL.LocalMove.main : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E] (M : Model F E), M.OK → ∀ {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V) (r k : ℕ) (P : LocNG.FPair H r), Module.finrank E V = k + 2 * r + 1 → P.RelG (LocNG.theta M) → ∀ h ∈ P.UW0, ∀ (d d' : LocNG.Datum P) (τ : Term V M r), LocNG.IsTermOver P d τ → LocNG.Datum.Moves h d d' → LocNG.IsTermOver P d' ⟨LocNG.img h τ.abelian₂, fun b => h (τ.f b), fun b => h (τ.f' b), τ.T, τ.T'⟩ ∧ (LocNG.BBne (H := H) ⟨LocNG.img h τ.abelian₂, fun b => h (τ.f b), fun b => h (τ.f' b), τ.T, τ.T'⟩ ↔ LocNG.BBne (H := H) τ) := by sorry
