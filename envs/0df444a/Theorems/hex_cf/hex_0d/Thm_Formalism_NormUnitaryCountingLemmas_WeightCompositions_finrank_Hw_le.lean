-- Prove2me | Theorems.hex_cf.hex_0d.Thm_Formalism_NormUnitaryCountingLemmas_WeightCompositions_finrank_Hw_le
-- name    : Formalism.NormUnitaryCountingLemmas.WeightCompositions.finrank_Hw_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-24T12:42:53.367609+00:00
-- url     : https://prove2.me/theorems/cf0d7156-93a6-4379-9117-b4f8c3d947bf
-- title:
--   Weight Compositions: finrank Hw le
-- statement:
--   The Weight Compositions construction uses the finrank Hw le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/NormUnitaryBounds/DetPolynomialWeights/LtSuccOfMemWeightCompositions.lean#L160-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/NormUnitaryBounds/DetPolynomialWeights/LtSuccOfMemWeightCompositions.lean#L160-L201

import Definitions.hex_85.hex_49.Def_Formalism_NormUnitaryBounds_Statement
import Definitions.hex_60.hex_b6.Def_Formalism_NormUnitaryBounds_DetPolynomialWeights_ShearCoefficients
import Definitions.hex_b9.hex_12.Def_Formalism_NormUnitaryBounds_DetPolynomialWeights_LtSuccOfMemWeightCompositions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
universe u
open Formalism Formalism.NormUnitaryCountingLemmas
open Formalism.NormUnitaryCountingLemmas.WeightCompositions
variable {N n : ℕ}
variable {K : Type u} [Field K] (ν : Fin N → ℕ)

theorem Formalism.NormUnitaryCountingLemmas.WeightCompositions.finrank_Hw_le (h3p : NormUnitaryPermutationInvariance.{u}) (σ : Equiv.Perm (Fin n)) (w : Fin n → ℕ) :
    Module.finrank K ↥(H K ν ⊓ weightedHomogeneousSubmodule K (coordWt N n) w) ≤
      Module.finrank K ↥(H K ν ⊓ weightedHomogeneousSubmodule K (coordWt N n) (w ∘ σ.symm)) := by sorry
