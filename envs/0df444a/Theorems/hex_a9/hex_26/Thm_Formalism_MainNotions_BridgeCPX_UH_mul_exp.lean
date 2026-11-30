-- Prove2me | Theorems.hex_a9.hex_26.Thm_Formalism_MainNotions_BridgeCPX_UH_mul_exp
-- name    : Formalism.MainNotions.BridgeCPX.UH_mul_exp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:00:31.705451+00:00
-- url     : https://prove2.me/theorems/a9261809-effd-4506-9af7-55e7582263c1
-- title:
--   Bridge CPX: UH mul exp
-- statement:
--   The Bridge CPX construction uses the UH mul exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCPX.lean#L956-L963
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCPX.lean#L956-L963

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
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {Hm Pc : Matrix (Fin n) (Fin n) ℂ}

theorem Formalism.MainNotions.BridgeCPX.UH_mul_exp (hP : IsCay ε Hm Pc) {g X : Matrix (Fin n) (Fin n) ℂ} (hg : g ∈ Formalism.QuantumDeterminants.UH Hm)
    (hX : Xᴴ * Hm + Hm * X = 0) (t : ℝ) :
    ∃ γ : UJ ε, umat γ = cj Pc g ∧
      cj Pc (g * NormedSpace.exp ((t : ℂ) • X)) = umat (γ * expG ε (cj Pc X) t) := by sorry
