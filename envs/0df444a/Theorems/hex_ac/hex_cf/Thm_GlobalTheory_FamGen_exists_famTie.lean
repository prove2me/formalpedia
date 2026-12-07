-- Prove2me | Theorems.hex_ac.hex_cf.Thm_GlobalTheory_FamGen_exists_famTie
-- name    : GlobalTheory.FamGen.exists_famTie
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:55:32.830489+00:00
-- url     : https://prove2.me/theorems/accf22d5-1d9c-5435-84be-6026ffaf8140
-- title:
--   Fam Gen: exists fam Tie
-- statement:
--   The Fam Gen construction uses the exists fam Tie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsLocalObjectFamilyClassesDetermineRows.lean#L33-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsLocalObjectFamilyClassesDetermineRows.lean#L33-L127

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

theorem GlobalTheory.FamGen.exists_famTie : ∀ (D : D7) (X : HidaSetting D) (Y : Full X) (u u' : D.what₂.Word), ∀ {Cl : Type} (TS : Set (TauC Y u u')) (cls : TauC Y u u' → Cl), (∀ t ∈ TS, t.G ≠ 0) → (∀ t ∈ TS, ∀ t' ∈ TS, cls t = cls t' → (Y.tO u u').rowOf t = (Y.tO u u').rowOf t') → ∀ t₀ ∈ TS, t₀.relevant → ∃ Fm : LocFam (zOf Y) Cl (NuC D), FamTie TS cls (nmlOf Y u u') (ptPN t₀) Fm ∧ (∀ p ∈ Fm.P, (Fm.FP p).RelG (LocNG.theta ((zOf Y).M p))) ∧ (∀ p ∈ Fm.P, ∃ (d : LocNG.Datum (Fm.FP p)) (t : Loc.Term (Vp D p) ((zOf Y).M p) D.R.rS), LocNG.IsTermOver (Fm.FP p) d t) ∧ (∀ p ∈ Fm.P, ∀ d ∈ Fm.Ds p, d ∈ (Fm.R p).RD) ∧ (∀ c, 0 ≤ Fm.rw c) := by sorry
