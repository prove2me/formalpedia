-- Prove2me | Theorems.hex_4e.hex_e8.Thm_GlobalTheory_LocNoDef_N_unitary
-- name    : GlobalTheory.LocNoDef.N_unitary
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:37:37.411506+00:00
-- url     : https://prove2.me/theorems/4ee82f0f-9dae-5c84-8639-8432b2dcba8b
-- title:
--   Loc No Def: N unitary
-- statement:
--   The Loc No Def construction uses the N unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalTermNoDefectPrimeToInvariants.lean#L24-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalTermNoDefectPrimeToInvariants.lean#L24-L33

import Mathlib
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_a0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameStandardLatticeHermitianIntegralStatement
import Definitions.hex_0a.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFamilyUnitriangularChangeOfMemFrameUnipotentStatement
import Definitions.hex_d1.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PairingLeadingMinorEqOfUnitriangularChangesStatement
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramDetJoinedFamilyEqPmNormDifferenceStatement
import Definitions.hex_44.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SaturatedSpanOfGramDetIsUnitIntegralLatticeStatement
import Definitions.hex_e8.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermNoDefectPrimeToInvariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LocNoDef
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]

theorem GlobalTheory.LocNoDef.N_unitary (H : HermSp M V) {r : ℕ} (Fr : FrameD H r) : ∀ n ∈ Fr.N, IsUnitary H n := by sorry
