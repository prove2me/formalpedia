-- Prove2me | Theorems.hex_9d.hex_44.Thm_GlobalTheory_Chain_ItAllTuples_isItW_smul
-- name    : GlobalTheory.Chain.ItAllTuples.isItW_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:49:26.308264+00:00
-- url     : https://prove2.me/theorems/9d444bb9-7450-536e-b5b4-314fc29ccbba
-- title:
--   It All Tuples: is It W smul
-- statement:
--   The It All Tuples construction uses the is It W smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PItYOfOne.lean#L20-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/PItYOfOne.lean#L20-L50

import Mathlib
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_0e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasInfExpOfOrder
import Definitions.hex_87.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIntertwinerOfIndexEq
import Definitions.hex_ad.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUniformRealThetaIntertwinerChainStepStatement
import Definitions.hex_eb.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealThetaIntertwinersProportionalOfDiscreteSerieStatement
import Definitions.hex_cb.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PItYOfOne
import Theorems.hex_09.hex_27.Thm_P2M_GlobalTheory_JointHarm_Minor_what__15a22b439849
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.ItAllTuples
variable {D : D7}

theorem GlobalTheory.Chain.ItAllTuples.isItW_smul {V W : HSp D} {S S' : D.what₂.Tau → SPar} {θ : InfFam D} {M : DSModel V S} {M' : DSModel W S'}
    {ω : GA D V × GA D W →* Module.End ℂ (WO V W → ℂ)} {pt : PolF D W.rank V.rank → (WO V W → ℂ)}
    {It : PolF D W.rank V.rank →ₗ[ℂ] SmT M' →ₗ[ℂ] SmT M} (h : IsItW θ M M' ω pt It) {c : ℂ} (hc : c ≠ 0) :
    IsItW θ M M' ω pt (c • It) := by sorry
