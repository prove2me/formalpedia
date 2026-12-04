-- Prove2me | Theorems.hex_4b.hex_80.Thm_GlobalTheory_LocNoDef_frame_mem_lamStd
-- name    : GlobalTheory.LocNoDef.frame_mem_lamStd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:37:38.158321+00:00
-- url     : https://prove2.me/theorems/4b8009fa-959f-54ca-8427-68101ba782a1
-- title:
--   Loc No Def: frame mem lam Std
-- statement:
--   The Loc No Def construction uses the frame mem lam Std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalTermNoDefectPrimeToInvariants.lean#L35-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalTermNoDefectPrimeToInvariants.lean#L35-L56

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

theorem GlobalTheory.LocNoDef.frame_mem_lamStd (H : HermSp M V) {r : ℕ} (Fr : FrameD H r) (L : Submodule M.L.O (H.Wb Fr.f))
    (hL : Fr.IsInner L) (b : Fin (r + 1)) : Fr.f b ∈ Fr.LamStd L := by sorry
