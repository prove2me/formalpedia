-- Prove2me | Theorems.hex_48.hex_c9.Thm_GlobalTheory_TopSteps_StdAdm_prodLatEquiv_act
-- name    : GlobalTheory.TopSteps.StdAdm.prodLatEquiv_act
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:02:42.238179+00:00
-- url     : https://prove2.me/theorems/48c90f15-96ca-581e-992f-c0260aec5731
-- title:
--   Std Adm: prod Lat Equiv act
-- statement:
--   The Std Adm construction uses the prod Lat Equiv act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleStd.lean#L114-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdmissibleStd.lean#L114-L116

import Mathlib
import Definitions.hex_67.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ResBound
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_88.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionSameSSOfLattices
import Definitions.hex_24.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodCoefficientRingPadicIntegersFinExt
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleStd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PhiGam GlobalTheory.AdmLoc GlobalTheory.Models GlobalTheory.TopSteps Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
open Formalism.MainNotions.N (twistRep coefRep)
open Formalism.GaloisCohomology (scalRep)
open TensorProduct
open scoped LaurentSeries PowerSeries Pointwise
open GlobalTheory GlobalTheory.TopSteps GlobalTheory.TopSteps.StdAdm
variable {G : Type} [Group G] [TopologicalSpace G] {Qp LL O : Type} [Field Qp] [Field LL] [Algebra Qp LL]
  [CommRing O] [Algebra O LL] [TopologicalSpace LL]

theorem GlobalTheory.TopSteps.StdAdm.prodLatEquiv_act (T T' : LocLat G Qp LL O) (g : G) (x : ↥(prodLat T T').L.T) :
    prodLatEquiv T T' (latRep (prodLat T T').L g x) =
      (latRep T.L g (prodLatEquiv T T' x).1, latRep T'.L g (prodLatEquiv T T' x).2) := by sorry
