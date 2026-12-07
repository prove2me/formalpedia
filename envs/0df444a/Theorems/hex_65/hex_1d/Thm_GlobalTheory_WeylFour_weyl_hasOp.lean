-- Prove2me | Theorems.hex_65.hex_1d.Thm_GlobalTheory_WeylFour_weyl_hasOp
-- name    : GlobalTheory.WeylFour.weyl_hasOp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:57:16.158642+00:00
-- url     : https://prove2.me/theorems/651d86e8-e6d6-5d68-84ee-dccdcc5ba552
-- title:
--   Weyl Four: weyl has Op
-- statement:
--   The Weyl Four construction uses the weyl has Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilOperatorForWeylElement.lean#L21-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeilOperatorForWeylElement.lean#L21-L182

import Mathlib
import Definitions.hex_9b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymp
import Definitions.hex_72.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualFor
import Definitions.hex_ad.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFourierSchwartzStableStatement
import Definitions.hex_52.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFourierDoubleReflectionStatement
import Definitions.hex_a1.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFourierSchrodingerIntertwineStatement
import Definitions.hex_7a.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLatticeIndicatorFourierStatement
import Definitions.hex_5d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFourierTransformSurjectiveIntegralStatement
import Definitions.hex_3d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdditiveCharacterProductFormula
import Definitions.hex_af.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatRestrictedProductCharStatement
import Definitions.hex_f7.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzAdelicEqSpanPureStatement
import Definitions.hex_ae.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzStatement
import Definitions.hex_dd.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarAdelicIntegralFormulaStatement
import Definitions.hex_ec.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilOperatorForWeylElement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeylFour
open scoped GlobalTheory.VacAny
open GlobalTheory.SympChange

theorem GlobalTheory.WeylFour.weyl_hasOp : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), IsStd ψ →
    (∀ᶠ v in cofinite, PsiUnr ψ v) → (∀ v : Pl F, ∃ x, psiLoc ψ v x ≠ 1) → ∀ (κ : Type) [Fintype κ] [DecidableEq κ],
    GlobalTheory.SympChange.HasOp ψ (GlobalTheory.SympChange.weylM (F := F) (κ := κ)) := by sorry
