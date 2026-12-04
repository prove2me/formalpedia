-- Prove2me | Theorems.hex_cf.hex_cc.Thm_GlobalTheory_LocOver_UnipOnto_mem_of_tri
-- name    : GlobalTheory.LocOver.UnipOnto.mem_of_tri
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:55:59.628733+00:00
-- url     : https://prove2.me/theorems/cfcc74b7-29f7-5e7c-8367-01a6d4faa59d
-- title:
--   Unip Onto: mem of tri
-- statement:
--   The Unip Onto construction uses the mem of tri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameDualUnipotentGroupActsUnitriangularOnto.lean#L301-L317
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameDualUnipotentGroupActsUnitriangularOnto.lean#L301-L317

import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualUnipotentGroupActsUnitriangularOnto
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
open GlobalTheory GlobalTheory.LocOver GlobalTheory.LocOver.UnipOnto
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)

theorem GlobalTheory.LocOver.UnipOnto.mem_of_tri {n : ℕ} (f g : Fin n → V) (hg : Tri E f g) :
    ∀ b, g b - f b ∈ Submodule.span E (f '' {a | a.val < b.val}) := by sorry
