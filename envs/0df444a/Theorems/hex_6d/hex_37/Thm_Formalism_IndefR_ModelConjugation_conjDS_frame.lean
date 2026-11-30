-- Prove2me | Theorems.hex_6d.hex_37.Thm_Formalism_IndefR_ModelConjugation_conjDS_frame
-- name    : Formalism.IndefR.ModelConjugation.conjDS_frame
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:51:38.30049+00:00
-- url     : https://prove2.me/theorems/6d371a46-1beb-564c-88ff-8d67e78fe4a2
-- title:
--   Model Conjugation: conj DS frame
-- statement:
--   The Model Conjugation construction uses the conj DS frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ModelConjugation.lean#L87-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ModelConjugation.lean#L87-L168

import Mathlib
import Definitions.hex_2b.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ZuckermanTensor_DiscreteSeriesHolds
import Definitions.hex_93.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_HarishChandraMultiplicityBound
import Definitions.hex_da.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_LowestKType
import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_68.hex_e7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_WeylBridge
import Definitions.hex_0e.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_ModelConjugation
import Theorems.hex_63.hex_81.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_HStrip_rev
import Theorems.hex_f5.hex_cd.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_rev
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped InnerProductSpace ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.ModelConjugation
open PI.ZuckTensorWork
variable {n : ℕ}

theorem Formalism.IndefR.ModelConjugation.conjDS_frame {N : ℕ} (hN : N = n) (εX : Fin n → Bool) (lamX : Fin n → ℝ) (hlam : Formalism.QuantumDeterminants.IsHCParam lamX)
    (h : ℝ) (hgap : Formalism.QuantumDeterminants.GapAtLeast εX lamX h) (hbig : 2 * (n : ℝ) < h)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (hσ : Formalism.MainNotions.S.IsDS εX lamX σ)
    (H' : Type) [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    (σ' : Matrix (Fin N) (Fin N) ℂ → (H' →L[ℂ] H')) (εM : Fin N → Bool) (lamM : Fin N → ℝ)
    (hσ' : Formalism.MainNotions.S.IsDS εM lamM σ')
    (hε : ∀ a, εM a = εX (Fin.rev (finCongr hN a))) (hl : ∀ a, lamM a = -lamX (Fin.rev (finCongr hN a)))
    (A : Matrix (Fin N) (Fin n) ℂ) (A' : Matrix (Fin n) (Fin N) ℂ) (h1 : A * A' = 1) (h2 : A' * A = 1)
    (hJ : Aᴴ * PI.UpqRep.Jm εM * A = PI.UpqRep.Jm εX) :
    ∃ U : H ≃ₗᵢ⋆[ℂ] H', (∀ m ∈ Formalism.MainNotions.S.UJset εX, ∀ x, U (σ m x) = σ' (A * m * A') (U x)) ∧
      ∃ k ∈ Formalism.MainNotions.S.UJset εM, ∃ W : Submodule ℂ H', FiniteDimensional ℂ W ∧ Formalism.MainNotions.S.IsKStableOn εM σ' W ∧
        ∀ w ∈ Formalism.MainNotions.S.lowKSub εX lamX σ, ∃ w' ∈ W, U w = σ' k w' := by sorry
