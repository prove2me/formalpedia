-- Prove2me | Theorems.hex_84.hex_e2.Thm_GlobalTheory_IndexCount_indexSum_holds
-- name    : GlobalTheory.IndexCount.indexSum_holds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:56:01.910652+00:00
-- url     : https://prove2.me/theorems/84e2ff95-2f09-551a-b257-34228c93f3bc
-- title:
--   Index Count: index Sum holds
-- statement:
--   The Index Count construction uses the index Sum holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IndexSumOfRank.lean#L71-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IndexSumOfRank.lean#L71-L73

import Mathlib
import Definitions.hex_ef.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LengthPosOfPosDef
import Definitions.hex_b1.hex_75.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdjFormula
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_20.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneSubSumLeProdOneSubRange
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SummableAbsNormRpowHeightOneSpectrum
import Definitions.hex_1b.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceLatticeIndexSumLeZetaSqSubOneStatement
import Definitions.hex_18.hex_18.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InertPlaceLatticeIndexSumBoundStatement
import Definitions.hex_0f.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinitePlaceSplitIdempotentOrInertStatement
import Definitions.hex_af.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSumOfRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RawLift
noncomputable section
open GlobalTheory GlobalTheory.IndexCount

theorem GlobalTheory.IndexCount.indexSum_holds : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 T : Type) (A : FamIn D.what₂.LL G Pl0 T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A), Laws R F → R.FullP → ∀ i, IndexSum (Wc D i) (Vc D i).rank := by sorry
