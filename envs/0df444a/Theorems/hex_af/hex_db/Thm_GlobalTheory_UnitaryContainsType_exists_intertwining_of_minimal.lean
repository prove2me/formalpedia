-- Prove2me | Theorems.hex_af.hex_db.Thm_GlobalTheory_UnitaryContainsType_exists_intertwining_of_minimal
-- name    : GlobalTheory.UnitaryContainsType.exists_intertwining_of_minimal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:50:00.855626+00:00
-- url     : https://prove2.me/theorems/afdbc8df-371f-54a9-87f4-ca6ceba13518
-- title:
--   Unitary Contains Type: exists intertwining of minimal
-- statement:
--   The Unitary Contains Type construction uses the exists intertwining of minimal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryGroupFiniteDimensionalRepContainsHighestW.lean#L164-L315
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryGroupFiniteDimensionalRepContainsHighestW.lean#L164-L315

import Mathlib
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_78.hex_da.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsHighestWeightIrreducibleUnitaryRepU
import Definitions.hex_61.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHarishChandraTypeDualWeylModuleFockNorm
import Definitions.hex_5a.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntertwinerOfSameHarishChandraParamUnitary
import Definitions.hex_41.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIrreducibleSmallRepUnitary
import Definitions.hex_e8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasModelOfAntitone
import Definitions.hex_15.hex_af.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsGoodFamily
import Definitions.hex_31.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryGroupFiniteDimensionalRepContainsHighestW
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.UnitaryContainsType

theorem GlobalTheory.UnitaryContainsType.exists_intertwining_of_minimal {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (Matrix.unitaryGroup (Fin n) ℂ) V)
    (hc : ∀ (l : Module.Dual ℂ V) (v : V), Continuous fun u => l (ρ u v))
    (S : Submodule ℂ V) (hS0 : S ≠ ⊥) (hS : ∀ g, ∀ v ∈ S, ρ g v ∈ S)
    (hmin : ∀ S' : Submodule ℂ V, S' ≤ S → (∀ g, ∀ v ∈ S', ρ g v ∈ S') → S' = ⊥ ∨ S' = S) :
    ∃ (lam : DomWeight n) (f : (GlobalTheory.Branching.smallRep (GlobalTheory.Branching.unitaryIncl n) lam).IntertwiningMap ρ),
      f ≠ 0 := by sorry
