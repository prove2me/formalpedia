-- Prove2me | Theorems.hex_4d.hex_67.Thm_Formalism_FourierDecayAlt_P_PBH_sum_over_rank_one_basis
-- name    : Formalism.FourierDecayAlt.P.PBH.sum_over_rank_one_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T06:52:15.268148+00:00
-- url     : https://prove2.me/theorems/4d67f9be-7585-542e-9bfc-c4720c0d2d30
-- title:
--   PBH: sum over rank one basis
-- statement:
--   The PBH construction uses the sum over rank one basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalUnipotentFirstBasisEqOne.lean#L81-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/RadicalUnipotentFirstBasisEqOne.lean#L81-L85

import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ec.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointStep
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
variable {k j ρ : ℕ}

theorem Formalism.FourierDecayAlt.P.PBH.sum_over_rank_one_basis {M : Type*} [AddCommMonoid M] (f : Fin (2 * (1 + ρ) + k + 1) → M) :
    ∑ i, f i = f (U.eB k 1 ρ (Sum.inl (Sum.inl 0))) + ∑ v, f (U.eB k 1 ρ (Sum.inl (Sum.inr v))) +
      f (U.eB k 1 ρ (Sum.inr 0)) := by sorry
