-- Prove2me | Theorems.hex_4a.hex_fe.Thm_GlobalTheory_SkewBasis_exists_orthonormal_on
-- name    : GlobalTheory.SkewBasis.exists_orthonormal_on
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:59:01.837273+00:00
-- url     : https://prove2.me/theorems/4afe9dad-3c68-539e-8798-0138bfbbb82f
-- title:
--   Skew Basis: exists orthonormal on
-- statement:
--   The Skew Basis construction uses the exists orthonormal on property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSkewOrthonormalBasisAdaptedFiltration.lean#L15-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSkewOrthonormalBasisAdaptedFiltration.lean#L15-L45

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_3a.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNilpotentAlgebraIsotropicFlagUnipotentRadi
import Definitions.hex_03.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSkewOrthonormalBasisAdaptedFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
noncomputable section
open GlobalTheory GlobalTheory.SkewBasis
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem GlobalTheory.SkewBasis.exists_orthonormal_on {d : ℕ} (p : Fin d → Prop) [DecidablePred p] (G : Submodule ℝ V)
    (hG : Module.finrank ℝ G = Fintype.card {i // p i}) :
    ∃ f : Fin d → V, (∀ i k, p i → p k → inner ℝ (f i) (f k) = if i = k then 1 else 0) ∧
      G = Submodule.span ℝ (f '' {i | p i}) := by sorry
