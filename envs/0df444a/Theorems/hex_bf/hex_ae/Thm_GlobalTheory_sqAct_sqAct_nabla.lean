-- Prove2me | Theorems.hex_bf.hex_ae.Thm_GlobalTheory_sqAct_sqAct_nabla
-- name    : GlobalTheory.sqAct_sqAct_nabla
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:53:45.545695+00:00
-- url     : https://prove2.me/theorems/bfae7180-a301-50b9-9382-1f82e996279b
-- title:
--   Global Theory: sq Act sq Act nabla
-- statement:
--   The Global Theory construction uses the sq Act sq Act nabla property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylModuleLeSpanExtremalTranslates.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylModuleLeSpanExtremalTranslates.lean#L13-L23

import Mathlib
import Definitions.hex_e6.hex_8e.Def_Formalism_LocalToGlobal_Divisibility_CoefMod
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_ba.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DualWeylModuleSimpleCharZeroStatement
import Definitions.hex_ea.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylModuleLeSpanExtremalTranslates
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV
open scoped Matrix
open GlobalTheory

theorem GlobalTheory.sqAct_sqAct_nabla (K : Type) [Field K] (n : ℕ) (lam : DomWeight n) (g h : GL (Fin n) K)
    (f : MvPolynomial (Fin n × Fin n) K) :
    sqAct K n lam g (sqAct K n lam h f) = sqAct K n lam (g * h) f := by sorry
