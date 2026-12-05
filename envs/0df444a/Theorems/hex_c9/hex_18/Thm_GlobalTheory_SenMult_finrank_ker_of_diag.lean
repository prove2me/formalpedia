-- Prove2me | Theorems.hex_c9.hex_18.Thm_GlobalTheory_SenMult_finrank_ker_of_diag
-- name    : GlobalTheory.SenMult.finrank_ker_of_diag
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:51:34.328769+00:00
-- url     : https://prove2.me/theorems/c91848cd-f192-518f-ade9-761b0824d2ac
-- title:
--   Sen Mult: finrank ker of diag
-- statement:
--   The Sen Mult construction uses the finrank ker of diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AevalEqZeroOfDiag.lean#L59-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AevalEqZeroOfDiag.lean#L59-L85

import Mathlib
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_2c.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_JSmul
import Definitions.hex_f5.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyOfDiagWith
import Definitions.hex_3e.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqOfExhaustive
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_c7.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapDcrisEqDdRCrystallineUnramified
import Definitions.hex_f0.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankSpanImageEqCard
import Definitions.hex_b4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanIsLinesOfGraded
import Definitions.hex_3f.hex_23.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsPtPrimitiveRoot
import Definitions.hex_d3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ISupIndepDdRE
import Definitions.hex_2f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeGradedOfLevelLe
import Definitions.hex_f6.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalEqZeroOfDiag
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SenMult
open PowerSeries Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc GlobalTheory.IndefiniteRowSideFullHecke.DiagonalQuotientEigen GlobalTheory.SenLines TensorProduct
open GlobalTheory.WachTie.MatF
variable {O F Q : Type} [CommRing O] [Field F] [Algebra O F] [AddCommGroup Q] [Module O Q]
open Classical

theorem GlobalTheory.SenMult.finrank_ker_of_diag [IsDomain O] [IsPrincipalIdealRing O] [IsFractionRing O F] [Module.Free O Q]
    [Module.Finite O Q] (f : Q →ₗ[O] Q) (S : Multiset F) (h : DiagWith (f.baseChange F) S) (c : O) :
    Module.finrank O (LinearMap.ker (f - c • LinearMap.id)) = S.count (algebraMap O F c) := by sorry
