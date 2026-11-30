-- Prove2me | Theorems.hex_62.hex_8c.Thm_P2M_Formalism_MainNotions_BridgeLemma_rep_mul_apply__f44375b57e6b
-- name    : P2M_Formalism_MainNotions_BridgeLemma_rep_mul_apply__f44375b57e6b
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T06:17:50.567258+00:00
-- url     : https://prove2.me/theorems/628ce98c-57ed-4c70-b312-b6a202b083b0
-- title:
--   P2 M Formalism Main Notions Bridge Lemma rep mul apply  f44375b57e6b: P2 M Formalism Main Notions Bridge Lemma rep mul apply  f44375b57e6b
-- statement:
--   The P2 M Formalism Main Notions Bridge Lemma rep mul apply  f44375b57e6b construction uses the P2 M Formalism Main Notions Bridge Lemma rep mul apply  f44375b57e6b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionConvolutionIdentity.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionConvolutionIdentity.lean#L30-L31

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_65.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionConvolutionIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory
open scoped InnerProductSpace ComplexOrder ENNReal
variable {G : Type} [Group G] {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem P2M_Formalism_MainNotions_BridgeLemma_rep_mul_apply__f44375b57e6b (σ : G →* (H →L[ℂ] H)) (g h : G) (x : H) : σ (g * h) x = σ g (σ h x) := by sorry

alias «Formalism».«MainNotions».«BridgeLemma».«rep_mul_apply'» := P2M_Formalism_MainNotions_BridgeLemma_rep_mul_apply__f44375b57e6b
