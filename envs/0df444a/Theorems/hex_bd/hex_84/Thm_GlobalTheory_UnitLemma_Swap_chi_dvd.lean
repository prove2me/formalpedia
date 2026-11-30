-- Prove2me | Theorems.hex_bd.hex_84.Thm_GlobalTheory_UnitLemma_Swap_chi_dvd
-- name    : GlobalTheory.UnitLemma.Swap.chi_dvd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:01:39.01939+00:00
-- url     : https://prove2.me/theorems/bd84d852-5336-5182-b70a-27ec9fd63c4b
-- title:
--   Swap: chi dvd
-- statement:
--   The Swap construction uses the chi dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvolutiveAlgebraProductIdentity.lean#L20-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/InvolutiveAlgebraProductIdentity.lean#L20-L71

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
variable {E : Type} [Field E] {C : Type} [CommRing C] [Algebra E C] [Module.Finite E C]

theorem GlobalTheory.UnitLemma.Swap.chi_dvd (g : C) (hs : (LinearMap.mulLeft E g).charpoly.Separable) (f : E[X]) (hf : aeval g f = 0) :
    (LinearMap.mulLeft E g).charpoly ∣ f := by sorry
