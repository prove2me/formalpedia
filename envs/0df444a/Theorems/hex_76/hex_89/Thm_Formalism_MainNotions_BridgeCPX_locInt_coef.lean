-- Prove2me | Theorems.hex_76.hex_89.Thm_Formalism_MainNotions_BridgeCPX_locInt_coef
-- name    : Formalism.MainNotions.BridgeCPX.locInt_coef
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:19:07.922263+00:00
-- url     : https://prove2.me/theorems/7689fe1c-d170-5da5-b6ca-222c8a974d41
-- title:
--   Bridge CPX: loc Int coef
-- statement:
--   The Bridge CPX construction uses the loc Int coef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCPX.lean#L557-L564
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BridgeCPX.lean#L557-L564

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
variable {n : ℕ} {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
attribute [local instance] msM
attribute [local instance] Formalism.MainNotions.BridgeCPX._p2m_local_instance_d64a1ba7b0_552
attribute [local instance] Formalism.MainNotions.BridgeCPX._p2m_local_instance_d64a1ba7b0_554
attribute [local instance] Formalism.MainNotions.BridgeCPX._p2m_local_instance_d64a1ba7b0_555

theorem Formalism.MainNotions.BridgeCPX.locInt_coef {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : IsURepOn (UJset ε) σ) (u w : H) :
    LocallyIntegrable (fun m : Matrix (Fin n) (Fin n) ℂ => ⟪u, σ m w⟫_ℂ) ((muG ε).map (fun y : UJ ε => umat y)) := by sorry
