-- Prove2me | Theorems.hex_59.hex_8f.Thm_PI_UnitaryGroupMassFormula_DLm_Gram_gf_zhat
-- name    : PI.UnitaryGroupMassFormula.DLm.Gram.gf_zhat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T08:42:47.492615+00:00
-- url     : https://prove2.me/theorems/598fdfdf-1a58-52c9-8640-d266a24a9aeb
-- title:
--   Gram: gf zhat
-- statement:
--   The Gram construction uses the gf zhat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/PFdGramCut.lean#L113-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DensityLemma/PFdGramCut.lean#L113-L115

import Definitions.hex_02.hex_7d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFramesCut
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_b7.hex_b6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFdGramCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]

theorem PI.UnitaryGroupMassFormula.DLm.Gram.gf_zhat (z z' : Fin (2 * r + k + 1) → ℂ) {g₁ g₂ : B.Mat k r} (hZ : Zhat k r z z' g₁ = Zhat k r z z' g₂) :
    Gf k r z z' g₁ = Gf k r z z' g₂ := by sorry
