-- Prove2me | Theorems.hex_a7.hex_b3.Thm_P2M_GlobalTheory_DblTr_dbl_eq__b72f2665d89d
-- name    : P2M_GlobalTheory_DblTr_dbl_eq__b72f2665d89d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:37:48.033906+00:00
-- url     : https://prove2.me/theorems/a7b33dd1-6f7f-523b-b0dc-f5b5f1758431
-- title:
--   P2 M Global Theory Dbl Tr dbl eq  b72f2665d89d: P2 M Global Theory Dbl Tr dbl eq  b72f2665d89d
-- statement:
--   The P2 M Global Theory Dbl Tr dbl eq  b72f2665d89d construction uses the P2 M Global Theory Dbl Tr dbl eq  b72f2665d89d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjLinEqOfEqOn.lean#L106-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjLinEqOfEqOn.lean#L106-L117

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ed.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingTrRep
import Definitions.hex_f5.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairRestrictionFirst
import Definitions.hex_ac.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzConjMem
import Definitions.hex_f3.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLocalOperator
import Definitions.hex_80.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDblCoordDblD
import Definitions.hex_35.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialFourierPreservesSchwartzL2Statement
import Definitions.hex_66.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialRightPreservesL2NormStatement
import Definitions.hex_5f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinEqOfEqOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.DblEval GlobalTheory.WeilTr
noncomputable section
open GlobalTheory GlobalTheory.DblTr
variable {F : Type} [Field F] [NumberField F]

theorem P2M_GlobalTheory_DblTr_dbl_eq__b72f2665d89d {κ : Type} [Fintype κ] (U : ((κ → AF F) → ℂ) ≃ₗ[ℂ] ((κ → AF F) → ℂ))
    (u : ((κ → AF F) → ℂ) →ₗ[ℂ] ((κ → AF F) → ℂ)) (hu : IsLocOp u) (hUu : ∀ Φ ∈ schA F κ, U Φ = u Φ)
    {Φ : (κ ⊕ κ → AF F) → ℂ} (hΦ : Φ ∈ schA F (κ ⊕ κ)) :
    partL U (partR (conjLin U.toLinearMap) Φ) = partL u (partR (conjLin u) Φ) ∧
      partL u (partR (conjLin u) Φ) ∈ schA F (κ ⊕ κ) := by sorry

alias «GlobalTheory».«DblTr».«dbl_eq'» := P2M_GlobalTheory_DblTr_dbl_eq__b72f2665d89d
