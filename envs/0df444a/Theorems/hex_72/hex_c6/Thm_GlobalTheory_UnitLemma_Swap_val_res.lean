-- Prove2me | Theorems.hex_72.hex_c6.Thm_GlobalTheory_UnitLemma_Swap_val_res
-- name    : GlobalTheory.UnitLemma.Swap.val_res
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:16:20.533102+00:00
-- url     : https://prove2.me/theorems/72c6c764-c9ff-5599-bbe9-f43667cb1633
-- title:
--   Swap: val res
-- statement:
--   The Swap construction uses the val res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvolutiveAlgebraProductIdentity.lean#L868-L908
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvolutiveAlgebraProductIdentity.lean#L868-L908

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e7.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ValIrreducible
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_14.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DualLattice
import Definitions.hex_21.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightedCountStableLatticesProductDescentGLStatement
import Definitions.hex_11.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountAndGramDetSignNormClassStatement
import Definitions.hex_5a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaGramDetEqOneOfSelfDualLatticeStatement
import Definitions.hex_a3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgebraProductIdentity
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map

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

theorem GlobalTheory.UnitLemma.Swap.val_res (m f : K.O[X]) (hm : m.Monic) (p q : K.E[X]) (hp : p.Monic) (hq : q.Monic)
    (d1 : p ∣ m.map (algebraMap K.O K.E)) (d2 : q ∣ m.map (algebraMap K.O K.E))
    (h0 : p ∣ f.map (algebraMap K.O K.E)) (h1 : q ∣ (1 - f).map (algebraMap K.O K.E)) :
    val K.O (resultant p q) = 0 := by sorry
