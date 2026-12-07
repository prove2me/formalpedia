-- Prove2me | Theorems.hex_7a.hex_e4.Thm_GlobalTheory_CuspGK_isGKSub_sInf
-- name    : GlobalTheory.CuspGK.isGKSub_sInf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:13:23.57148+00:00
-- url     : https://prove2.me/theorems/7ae42460-d3c5-5706-836e-d272ea4cef86
-- title:
--   Cusp GK: is GKSub s Inf
-- statement:
--   The Cusp GK construction uses the is GKSub s Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GKSubmoduleInfimumAndIrreducibleSupremum.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GKSubmoduleInfimumAndIrreducibleSupremum.lean#L29-L31

import Mathlib
import Definitions.hex_c3.hex_27.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RangeSndRel
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_bf.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsAllTiedNotStable
import Definitions.hex_46.hex_53.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesHermitianUniqueOfClassification
import Definitions.hex_1e.hex_b7.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_FinitePartTypes
import Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AutomorphicFormUniformLimitDiscreteSeriesSeriesStatement
import Definitions.hex_7a.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_MultLemmas
import Definitions.hex_06.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSumOfMemMultSpan
import Definitions.hex_b1.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AbstractCompleteReducibilityStatement
import Definitions.hex_36.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspFormFiniteDimCompactStableStatement
import Definitions.hex_70.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspFormFiniteDimFrameStableStatement
import Definitions.hex_35.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GKSubmoduleInfimumAndIrreducibleSupremum
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open scoped TensorProduct
open Classical
noncomputable section
open GlobalTheory GlobalTheory.CuspGK
variable {D : D7} (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) {V : HSp D} {S : D.what₂.Tau → SPar}
  (M : Formalism.IndefR.Mult.DSModel V S)

theorem GlobalTheory.CuspGK.isGKSub_sInf (s : Set (Submodule ℂ (GA D V → ℂ))) (h : ∀ A ∈ s, IsGKSub θ M A) : IsGKSub θ M (sInf s) := by sorry
