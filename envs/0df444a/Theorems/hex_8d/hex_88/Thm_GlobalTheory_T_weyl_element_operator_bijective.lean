-- Prove2me | Theorems.hex_8d.hex_88.Thm_GlobalTheory_T_weyl_element_operator_bijective
-- name    : GlobalTheory.T.weyl_element_operator_bijective
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T01:49:16.605013+00:00
-- url     : https://prove2.me/theorems/8d88fa53-5b8d-5382-a4c2-df3a07ec65cf
-- title:
--   T: weyl element operator bijective
-- statement:
--   The T construction uses the weyl element operator bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeylElementOperatorBijectiveStatement.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeylElementOperatorBijectiveStatement.lean#L9-L12

import Mathlib
import Definitions.hex_2c.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylElementOperatorBijective
import Definitions.hex_12.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasOpBOfMemClosure
import Definitions.hex_7b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeylElementOperatorBijectiveStatement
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped GlobalTheory.VacAny
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.weyl_element_operator_bijective : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), IsStd ψ → (∀ᶠ v in cofinite, PsiUnr ψ v) →
    (∀ v : Pl F, ∃ x, psiLoc ψ v x ≠ 1) → ∀ (κ : Type) [Fintype κ] [DecidableEq κ],
    GlobalTheory.SympChangeBij.HasOpB ψ (GlobalTheory.SympChange.weylM (F := F) (κ := κ)) := by sorry
