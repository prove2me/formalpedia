-- Prove2me | Theorems.hex_7f.hex_23.Thm_GlobalTheory_LocOver_UnipLevi_comb_mem
-- name    : GlobalTheory.LocOver.UnipLevi.comb_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T03:37:57.456479+00:00
-- url     : https://prove2.me/theorems/7f230272-01cb-5129-b24c-6e4960db4949
-- title:
--   Unip Levi: comb mem
-- statement:
--   The Unip Levi construction uses the comb mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitriangularChangeFrameUnipotent.lean#L62-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitriangularChangeFrameUnipotent.lean#L62-L73

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualUnipotentGroupActsUnitriangularOnto
import Definitions.hex_9d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularChangeFrameUnipotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.LocOver GlobalTheory.LocOver.UnipLevi
open GlobalTheory.LocOver.UnipOnto
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r : ℕ}
  (Fr : FrameD H r) (L : Submodule M.L.O (H.Wb Fr.f))
variable {Fr L}
variable (Fr L)

theorem GlobalTheory.LocOver.UnipLevi.comb_mem (β : Fin r → E) (hβ : ∀ a, β a ∈ M.L.O) :
    (∑ a, β a • Fr.e a) ∈ Fr.LamStd L ∧ ∀ v ∈ Gen Fr L, H.h v (∑ a, β a • Fr.e a) ∈ M.L.O := by sorry
