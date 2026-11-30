-- Prove2me | Theorems.hex_9c.hex_ff.Thm_GlobalTheory_TraceJacobian_exists_trace_eq
-- name    : GlobalTheory.TraceJacobian.exists_trace_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T05:12:47.388933+00:00
-- url     : https://prove2.me/theorems/9cff705b-dbfe-5a48-bed1-7ea3ee88e040
-- title:
--   Trace Jacobian: exists trace eq
-- statement:
--   The Trace Jacobian construction uses the exists trace eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ConstantDvdTraceOfJacobianFiniteColength.lean#L56-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ConstantDvdTraceOfJacobianFiniteColength.lean#L56-L169

import Mathlib
import Definitions.hex_cf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsUnitDetOfProductMapNeZero
import Definitions.hex_d2.hex_21.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MvPowerSeriesSubstConstTermsLocalAlgHomSpec
import Definitions.hex_12.hex_83.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsTraceEqFormMulDiagonal
import Definitions.hex_57.hex_54.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ConstantDvdTraceOfJacobianFiniteColength
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries
open scoped TensorProduct
open GlobalTheory GlobalTheory.TraceJacobian
open DiscrJacobian

theorem GlobalTheory.TraceJacobian.exists_trace_eq {A B σ : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    [CommRing B] [Fintype σ] [DecidableEq σ] [Algebra A B] [Algebra (MvPowerSeries σ A) B]
    [IsScalarTower A (MvPowerSeries σ A) B] [Module.Free A B] [Module.Finite A B]
    (hsurj : Function.Surjective (algebraMap (MvPowerSeries σ A) B))
    (f : σ → MvPowerSeries σ A) (hf0 : ∀ i, algebraMap _ B (f i) = 0)
    (ε : B →+* ResidueField A)
    (hε : ∀ s : MvPowerSeries σ A, ε (algebraMap _ B s) = residue A (constantCoeff s))
    (hW : ∀ a : Matrix σ σ B, (∀ i, algebraMap A B (constantCoeff (f i)) =
        ∑ j, a i j * -algebraMap (MvPowerSeries σ A) B (X j)) →
      a.det ∉ (maximalIdeal A).map (algebraMap A B)) :
    ∃ lam : B →ₗ[A] A, ∀ x : B, Algebra.trace A B x =
      lam (x * algebraMap _ B (Matrix.of fun i j => pderiv A j (f i)).det) := by sorry
