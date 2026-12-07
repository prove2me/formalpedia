-- Prove2me | Theorems.hex_63.hex_8e.Thm_GlobalTheory_WhittakerMeets_local_sum_ne_zero
-- name    : GlobalTheory.WhittakerMeets.local_sum_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:22:01.644827+00:00
-- url     : https://prove2.me/theorems/638e7b8b-7ad6-56c4-b8d3-ed89752eb7a4
-- title:
--   Whittaker Meets: local sum ne zero
-- statement:
--   The Whittaker Meets construction uses the local sum ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GoodIdempotentIrreducibleCharacterGenericSumNeZe.lean#L33-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GoodIdempotentIrreducibleCharacterGenericSumNeZe.lean#L33-L50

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

theorem GlobalTheory.WhittakerMeets.local_sum_ne_zero {p : ℕ} [hp : Fact p.Prime] {r : ℕ} [Fintype (unip (ZMod p) r)] (θ : GL (Fin r) (ZMod p) → ℂ)
    (hθ : GlobalTheory.IndefiniteRowSideFullHecke.CuspidalProductMultiplicity.IsCuspProdChar θ) (θ' : Multiplicative (ZMod p) →* ℂˣ) (h' : θ' ≠ 1) :
    ∑ h : unip (ZMod p) r, θ h *
      (((θ' (Multiplicative.ofAdd (Formalism.L2.NX.supSum r ((h : GL (Fin r) (ZMod p)) : Matrix (Fin r) (Fin r) (ZMod p)))))⁻¹ : ℂˣ) : ℂ)
      ≠ 0 := by sorry
