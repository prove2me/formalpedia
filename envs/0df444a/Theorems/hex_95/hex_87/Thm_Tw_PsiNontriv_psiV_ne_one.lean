-- Prove2me | Theorems.hex_95.hex_87.Thm_Tw_PsiNontriv_psiV_ne_one
-- name    : Tw.PsiNontriv.psiV_ne_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:46:49.693982+00:00
-- url     : https://prove2.me/theorems/958737eb-2b38-5bcd-9556-d1187291a405
-- title:
--   Psi Nontriv: psi V ne one
-- statement:
--   The Psi Nontriv construction uses the psi V ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/TwistedSums/StandardTraceAdelicAddCharLocalComponentNeOne.lean#L62-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/TwistedSums/StandardTraceAdelicAddCharLocalComponentNeOne.lean#L62-L106

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_4a.hex_b2.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_a3.hex_82.Def_Development_WeilBound_ThetaLifts_TowerModels_TwistedSums_StandardTraceAdelicAddCharLocalComponentNeOne
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice
open IsDedekindDomain NumberField MeasureTheory Matrix
open Classical
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model HasExp SplitsFully Chars)
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open scoped GlobalTheory.VacAny
noncomputable section
open Tw Tw.PsiNontriv
open _root_.GlobalTheory
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels WithZero
open scoped nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]

theorem Tw.PsiNontriv.psiV_ne_one : ∀ {F : Type} [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsStd ψ →
    ∀ v : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl F, GlobalTheory.VacAny.psiV ψ v ≠ 1 := by sorry
