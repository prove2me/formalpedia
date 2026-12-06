-- Prove2me | Theorems.hex_b7.hex_ce.Thm_GlobalTheory_FamGen_mem_clsLoc_self
-- name    : GlobalTheory.FamGen.mem_clsLoc_self
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:55:51.667958+00:00
-- url     : https://prove2.me/theorems/b7ce0551-4f8a-5ca5-bc01-0437b2a4be2f
-- title:
--   Fam Gen: mem cls Loc self
-- statement:
--   The Fam Gen construction uses the mem cls Loc self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsLocalObjectFamilyClassesDetermineRows.lean#L20-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsLocalObjectFamilyClassesDetermineRows.lean#L20-L31

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_39.hex_f1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FamDefs
import Definitions.hex_80.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalTermLiesOverLocalDatumAfterIsometryStatement
import Definitions.hex_27.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BaseDataOfGlobalTermStatement
import Definitions.hex_74.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitRepsOver
import Definitions.hex_8d.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDataWithTermSingleOrbitPrimeToStatement
import Definitions.hex_dd.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermsAtPointOfRelevantTermRelevantFiniteStatement
import Definitions.hex_df.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermsSameRowSameWeightSameLocalDataStatement
import Definitions.hex_c3.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsLocalObjectFamilyClassesDetermineRows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc Formalism.L2.SG.NGLocModel Formalism.L2.SG.FamDefs
open scoped Classical
open GlobalTheory GlobalTheory.FamGen
open Formalism.MainNotions.S.Lat GlobalTheory.LocOver
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.FamGen.mem_clsLoc_self {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
    (M : Formalism.MainNotions.S.Loc.Model F E) {r : ℕ} (Y0 : Matrix (Fin (r + 1)) (Fin (r + 1)) E) : Y0 ∈ clsLoc M Y0 := by sorry
