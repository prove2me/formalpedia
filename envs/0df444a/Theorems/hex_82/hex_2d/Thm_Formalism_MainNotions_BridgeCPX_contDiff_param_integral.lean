-- Prove2me | Theorems.hex_82.hex_2d.Thm_Formalism_MainNotions_BridgeCPX_contDiff_param_integral
-- name    : Formalism.MainNotions.BridgeCPX.contDiff_param_integral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:17:04.776835+00:00
-- url     : https://prove2.me/theorems/822d8c5b-cbc8-536b-bd21-895c5c05e119
-- title:
--   Bridge CPX: cont Diff param integral
-- statement:
--   The Bridge CPX construction uses the cont Diff param integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCPX.lean#L27-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCPX.lean#L27-L44

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_87.hex_64.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_CartanInvolutionConjTransposeMul
import Definitions.hex_7b.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_RightDerivativeZeroOutsideSupport
import Definitions.hex_40.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_DecayHypothesisOfLargeConstants
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_df.hex_7d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCPX
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped InnerProductSpace ContDiff Convolution
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCPX
open Formalism.MainNotions.S Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [hB : BorelSpace E]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedSpace ℂ V] [IsScalarTower ℝ ℂ V]

theorem Formalism.MainNotions.BridgeCPX.contDiff_param_integral {μ : Measure E} {f : E → V} (hf : LocallyIntegrable f μ) {Ψ : P → E → ℂ}
    {k : Set E} (hk : IsCompact k) (hΨ0 : ∀ p x, x ∉ k → Ψ p x = 0) (hΨ : ContDiff ℝ ∞ (Function.uncurry Ψ)) :
    ContDiff ℝ ∞ (fun p => ∫ y, Ψ p y • f y ∂μ) := by sorry
