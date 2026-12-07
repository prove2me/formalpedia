-- Prove2me | Theorems.hex_4a.hex_0a.Thm_GlobalTheory_ConjDegree_conj_add
-- name    : GlobalTheory.ConjDegree.conj_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:59:14.66059+00:00
-- url     : https://prove2.me/theorems/4a0addac-78a9-5102-8e56-0906d7262301
-- title:
--   Conj Degree: conj add
-- statement:
--   The Conj Degree construction uses the conj add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodConjugateNotMemFiltrationOne.lean#L275-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodConjugateNotMemFiltrationOne.lean#L275-L280

import Mathlib
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
import Definitions.hex_1e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjCongr
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_87.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdDvdNorm
import Definitions.hex_75.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatePeriodMemFiltrationZero
import Definitions.hex_9b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdDegreeOfNotMemFilTwo
import Definitions.hex_ab.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodRingEmbeddingProperties
import Definitions.hex_ca.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LtSeriesCoeffEqZero
import Definitions.hex_2e.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EvaluationPowerSeriesShift
import Definitions.hex_a5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodRingNoZeroDivisors
import Definitions.hex_12.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodTensorMapInjective
import Definitions.hex_fe.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiedTensorInj
import Definitions.hex_f1.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffEqZeroOfStable
import Definitions.hex_c1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismOfRegular
import Definitions.hex_0f.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusEigenFilOneIsUnitExactDegree
import Definitions.hex_29.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineTIsUnitBcrisAndUniformizerBdRPlus
import Definitions.hex_6b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalPeriodRingsDataUnramifiedLaws
import Definitions.hex_1d.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodConjugateNotMemFiltrationOne
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.PMC GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.BKReal GlobalTheory.ConjPeriod
open GlobalTheory.MemLoc GlobalTheory.ConjNorm Formalism.BasicNotions.Examples₂.LB GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.ConjDegree
variable {l : ℕ} [hl : Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
variable (T : LocTied l P AI) (K : FinExt l)

theorem GlobalTheory.ConjDegree.conj_add {j : ℕ} {s : ↥K.1 →ₐ[ℚ_[l]] Om l} (h : Compat T K (j + fK K) s) (b : BK K) :
    conj T K (j + fK K) s h b = conj T K j s (compat_of_add T K h) (frobB K b) := by sorry
