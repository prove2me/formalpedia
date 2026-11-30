-- Prove2me | Theorems.hex_bf.hex_a4.Thm_GlobalTheory_UnitLemma_Swap_half_quot
-- name    : GlobalTheory.UnitLemma.Swap.half_quot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:16:08.861816+00:00
-- url     : https://prove2.me/theorems/bfa4d99b-8648-53d3-9a44-7ed03151ed60
-- title:
--   Swap: half quot
-- statement:
--   The Swap construction uses the half quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvolutiveAlgebraProductIdentity.lean#L774-L845
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvolutiveAlgebraProductIdentity.lean#L774-L845

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e7.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ValIrreducible
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_14.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DualLattice
import Definitions.hex_21.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightedCountStableLatticesProductDescentGLStatement
import Definitions.hex_11.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountAndGramDetSignNormClassStatement
import Definitions.hex_5a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaGramDetEqOneOfSelfDualLatticeStatement
import Definitions.hex_a3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgebraProductIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Swap
open GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Orbit Polynomial
variable {K : UQ}

theorem GlobalTheory.UnitLemma.Swap.half_quot (B : InvAlg K) {e f : B.A} (hi : e * e = e) (hef : e + f = 1) (hs : B.σ e = f) :
    Half B e (Ideal.Quotient.mkₐ K.E (Ideal.span {f})) ∧
      B.P = (LinearMap.mulLeft K.E (Ideal.Quotient.mk (Ideal.span {f}) B.g)).charpoly *
        (LinearMap.mulLeft K.E (Ideal.Quotient.mk (Ideal.span {e}) B.g)).charpoly := by sorry
