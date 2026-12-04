-- Prove2me | Theorems.hex_b1.hex_94.Thm_GlobalTheory_TrivWedge_dsig_equiv
-- name    : GlobalTheory.TrivWedge.dsig_equiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T12:01:44.64424+00:00
-- url     : https://prove2.me/theorems/b194e3f0-860b-5e68-9249-80988a23447e
-- title:
--   Triv Wedge: dsig equiv
-- statement:
--   The Triv Wedge construction uses the dsig equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TrivialWedgeDecompositionDiscreteSeriesLargeGaps.lean#L24-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TrivialWedgeDecompositionDiscreteSeriesLargeGaps.lean#L24-L42

import Mathlib
import Definitions.hex_96.hex_7d.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_IsDSOfIsDG
import Definitions.hex_f6.hex_b1.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_PieriTensorDecompositionStatement
import Definitions.hex_f8.hex_32.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorDecompositionParametersStatement
import Definitions.hex_99.hex_d8.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_DiscreteSeriesParameterUniqueStatement
import Definitions.hex_35.hex_f1.Def_CompanionTheory_AutomorphicTheory_PieriRules_ThetaBesselIsometries_TensorDecompositionInjectiveParameters
import Definitions.hex_96.hex_4f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ChainRuleSmooth_ExpIntertwine
import Definitions.hex_39.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TrivialWedgeDecompositionDiscreteSeriesLargeGaps
import Theorems.hex_e2.hex_43.Thm_Gp91_GlobalTheory_DSInequiv_dsig_equiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.TrivWedge
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
variable {R R' : Rep k r}

theorem GlobalTheory.TrivWedge.dsig_equiv (U : R.H ≃ₗᵢ[ℂ] R'.H) (hU : ∀ g ∈ GG k r, ∀ x, U (R.σ g x) = R'.σ g (U x))
    {X : Mx k r} (hX : PI.UpqRep.InLieHpk k r X) (v : R.H) :
    PI.UpqRep.dsig (k := k) (r := r) R'.σ X (U v) = U (PI.UpqRep.dsig (k := k) (r := r) R.σ X v) := by sorry
