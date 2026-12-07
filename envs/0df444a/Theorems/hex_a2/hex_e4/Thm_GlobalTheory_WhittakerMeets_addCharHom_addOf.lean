-- Prove2me | Theorems.hex_a2.hex_e4.Thm_GlobalTheory_WhittakerMeets_addCharHom_addOf
-- name    : GlobalTheory.WhittakerMeets.addCharHom_addOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:23:58.294944+00:00
-- url     : https://prove2.me/theorems/a2e483f7-69fc-56f3-a486-fc570a09049f
-- title:
--   Whittaker Meets: add Char Hom add Of
-- statement:
--   The Whittaker Meets construction uses the add Char Hom add Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GoodIdempotentIrreducibleCharacterGenericSumNeZe.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GoodIdempotentIrreducibleCharacterGenericSumNeZe.lean#L28-L31

import Mathlib
import Definitions.hex_2d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteTwistFrameExtraExcludedOverSmallPrimes
import Definitions.hex_cd.hex_39.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ExpDefs
import Definitions.hex_19.hex_c2.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingHomOfBaseOrderToFraction
import Definitions.hex_d1.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleCharacterGoodIdempotentCuspidalProduc
import Definitions.hex_54.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericMultOneDimOf
import Definitions.hex_1b.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhittakerSpaceDimParabolicInductionCuspidalEqOneStatement
import Definitions.hex_10.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodIdempotentIrreducibleCharacterGenericSumNeZe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.HeightCounting
noncomputable section
open GlobalTheory GlobalTheory.WhittakerMeets
open Formalism.L2.DIV GlobalTheory.FinGL

theorem GlobalTheory.WhittakerMeets.addCharHom_addOf {p r : ℕ} (θ : Multiplicative (ZMod p) →* ℂˣ) (h : unip (ZMod p) r) :
    ((addCharHom (addOf θ) (supHom (ZMod p) r) h : ℂˣ) : ℂ) =
      (θ (Multiplicative.ofAdd (Formalism.L2.NX.supSum r ((h : GL (Fin r) (ZMod p)) : Matrix (Fin r) (Fin r) (ZMod p)))) : ℂ) := by sorry
