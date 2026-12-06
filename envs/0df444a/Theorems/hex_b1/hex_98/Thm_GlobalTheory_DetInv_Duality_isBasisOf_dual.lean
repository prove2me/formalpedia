-- Prove2me | Theorems.hex_b1.hex_98.Thm_GlobalTheory_DetInv_Duality_isBasisOf_dual
-- name    : GlobalTheory.DetInv.Duality.isBasisOf_dual
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:46:46.409506+00:00
-- url     : https://prove2.me/theorems/b19899e8-7f84-5102-8788-290b9fb0b84b
-- title:
--   Duality: is Basis Of dual
-- statement:
--   The Duality construction uses the is Basis Of dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DatumTieLatticeCompatibility.lean#L22-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DatumTieLatticeCompatibility.lean#L22-L76

import Mathlib
import Definitions.hex_f4.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LieInj
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_43.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichKernelRangeExactStatement
import Definitions.hex_c4.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralFunctionalExtensionStatement
import Definitions.hex_ef.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumTieNumberFieldPointStatement
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenspacesOfRingHomsIndependent
import Definitions.hex_f5.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwinerMapsEigenspaces
import Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumTieLatticeCompatibility
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv GlobalTheory.HTLat GlobalTheory.CompHt GlobalTheory.PDivGroup Matrix TensorProduct NumberField CategoryTheory
open GlobalTheory GlobalTheory.DetInv GlobalTheory.DetInv.Duality
variable {C : Type} [Field C] {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C]
  {V : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V] {h q : ℕ}

theorem GlobalTheory.DetInv.Duality.isBasisOf_dual (hv : v.Integers O) (B : V →ₗ[C] V →ₗ[C] C)
    (rep : ∀ F : V →ₗ[C] C, ∃ x, ∀ w, B w x = F w) (e : V →ₗ[C] V) (A : V →ₗ[C] (Fin h → C))
    (S U : Submodule C V) (heU : ∀ x, e x ∈ U) (heS : ∀ w ∈ S, ∀ x, B w (e x) = B w x)
    (k1 : ∀ w ∈ S, ∀ x, A x = 0 → B w x = 0)
    (k2 : ∀ x ∈ U, (∀ w ∈ S, B w x = 0) → A x = 0)
    (L : Submodule O V) (hL : L.FG) (hLS : ∀ w ∈ S, ∃ a : O, a ≠ 0 ∧ a • w ∈ L)
    (z : Fin q → V) (hz : Submodule.span O (Set.range z) = L ⊓ S.restrictScalars O)
    (x : Fin q → V) (hxU : ∀ j, x j ∈ U) (hx : ∀ i j, B (z i) (x j) = if i = j then 1 else 0)
    (M : Submodule O (Fin h → C))
    (hM : ∀ m, m ∈ M ↔ ∃ t, (∀ w ∈ L, B w t ∈ (algebraMap O C).range) ∧ A (e t) = m) :
    IsBasisOf C M (fun j => A (x j)) := by sorry
