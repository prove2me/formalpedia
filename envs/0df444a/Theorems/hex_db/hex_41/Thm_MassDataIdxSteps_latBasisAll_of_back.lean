-- Prove2me | Theorems.hex_db.hex_41.Thm_MassDataIdxSteps_latBasisAll_of_back
-- name    : MassDataIdxSteps.latBasisAll_of_back
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:53:25.489202+00:00
-- url     : https://prove2.me/theorems/db41a881-f8e0-5470-af9f-2080dae48f45
-- title:
--   Mass Data Idx Steps: lat Basis All of back
-- statement:
--   The Mass Data Idx Steps construction uses the lat Basis All of back property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/LatBasisAllOfBack.lean#L58-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeIndices/LatBasisAllOfBack.lean#L58-L62

import Mathlib
import Definitions.hex_a0.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondEmbeddingEqStar
import Definitions.hex_87.hex_78.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_LatBasisAllOfBack
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets NumberField IsDedekindDomain Formalism.BasicNotions
  Formalism.L2.SG.HidaSetting
open scoped TensorProduct Matrix
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)

theorem MassDataIdxSteps.latBasisAll_of_back
    (hB : ∀ θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p, IsSplitEquiv X p θ → DualBack X p θ) :
    LatBasisAll X p := by sorry
