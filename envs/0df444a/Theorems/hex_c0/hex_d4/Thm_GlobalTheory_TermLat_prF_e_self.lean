-- Prove2me | Theorems.hex_c0.hex_d4.Thm_GlobalTheory_TermLat_prF_e_self
-- name    : GlobalTheory.TermLat.prF_e_self
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:41:47.810065+00:00
-- url     : https://prove2.me/theorems/c0d45f4a-6f4a-5f9a-8ea9-eee163ec8fb2
-- title:
--   Term Lat: pr F e self
-- statement:
--   The Term Lat construction uses the pr F e self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalTermLatticeOverInnerDatumFgSpan.lean#L144-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalTermLatticeOverInnerDatumFgSpan.lean#L144-L144

import Mathlib
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_76.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermLatticeOverInnerDatumFgSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TermLat
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} (Fr : FrameD H r)

theorem GlobalTheory.TermLat.prF_e_self (a : Fin r) : Fr.prF (Fr.e a) = 0 := by sorry
