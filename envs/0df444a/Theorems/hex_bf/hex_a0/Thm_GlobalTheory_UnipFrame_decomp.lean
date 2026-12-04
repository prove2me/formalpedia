-- Prove2me | Theorems.hex_bf.hex_a0.Thm_GlobalTheory_UnipFrame_decomp
-- name    : GlobalTheory.UnipFrame.decomp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:41:43.982042+00:00
-- url     : https://prove2.me/theorems/bfa0e7df-ab39-5847-b24c-53134e14a0be
-- title:
--   Unip Frame: decomp
-- statement:
--   The Unip Frame construction uses the decomp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUnitaryFrameDual.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsUnitaryFrameDual.lean#L50-L52

import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_1c.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnitaryFrameDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
open GlobalTheory GlobalTheory.UnipFrame
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} (Fr : FrameD H r)

theorem GlobalTheory.UnipFrame.decomp (v : V) : v = (∑ a, H.h v (Fr.es a) • Fr.f a.castSucc) + Fr.prF v +
    ∑ a, H.h v (Fr.f a.castSucc) • Fr.es a := by sorry
