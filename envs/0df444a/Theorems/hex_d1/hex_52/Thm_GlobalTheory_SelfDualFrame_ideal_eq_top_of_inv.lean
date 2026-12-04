-- Prove2me | Theorems.hex_d1.hex_52.Thm_GlobalTheory_SelfDualFrame_ideal_eq_top_of_inv
-- name    : GlobalTheory.SelfDualFrame.ideal_eq_top_of_inv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:39:53.897476+00:00
-- url     : https://prove2.me/theorems/d15285ae-7a94-581f-9e19-254264f34d9d
-- title:
--   Self Dual Frame: ideal eq top of inv
-- statement:
--   The Self Dual Frame construction uses the ideal eq top of inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsDualFamilyInSelfDualLattice.lean#L95-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsDualFamilyInSelfDualLattice.lean#L95-L151

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPrincipalIdealRingOfHenselian
import Definitions.hex_4a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDualFamilyInSelfDualLattice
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
open GlobalTheory GlobalTheory.SelfDualFrame
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]

theorem GlobalTheory.SelfDualFrame.ideal_eq_top_of_inv [IsNonarchimedeanLocalField F] [CharZero F] (L : LocE F E) :
    ∀ J : Ideal L.O, (∀ d : E, (∀ j ∈ J, d * (j : E) ∈ L.O) → d ∈ L.O) → J = ⊤ := by sorry
