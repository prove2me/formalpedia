-- Prove2me | Theorems.hex_98.hex_87.Thm_GlobalTheory_SenMult_senLat_of_coeff
-- name    : GlobalTheory.SenMult.senLat_of_coeff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T10:51:43.868528+00:00
-- url     : https://prove2.me/theorems/9887c159-e096-59c7-9b4a-c71b3e10adb6
-- title:
--   Sen Mult: sen Lat of coeff
-- statement:
--   The Sen Mult construction uses the sen Lat of coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AevalEqZeroOfDiag.lean#L538-L570
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AevalEqZeroOfDiag.lean#L538-L570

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
open Formalism.MainNotions
set_option maxHeartbeats 1000000

theorem GlobalTheory.SenMult.senLat_of_coeff {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P} (hT : LocTied l P AI)
    {H : LocHW l P} {E : LocFon l P AI H} (C : LocCmpT l P AI H E) {K LL : FinExt l} (hA : CaseA K LL)
    (Pt : ZMod (Module.finrank ℚ_[l] ↥(K0 K)) → ↥LL.1 → (↥K.1 →ₐ[ℚ_[l]] ↥LL.1) → Prop)
    (hPt : ∀ i ζ τ, H.IsPt hA.2.2 i ζ τ → Pt i ζ (GlobalTheory.IndefiniteRowSideFullHecke.GradedSeries.resEmb hA.2.2 τ))
    (h4 : DeltaInvariantLattices.P4W (H.W K 1 LL hA.2.2) Pt) : tableLineDegreeTwo.SenLat (H.W K 1 LL hA.2.2) := by sorry
