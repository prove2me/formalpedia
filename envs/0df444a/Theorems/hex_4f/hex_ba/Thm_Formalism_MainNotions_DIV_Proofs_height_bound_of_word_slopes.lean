-- Prove2me | Theorems.hex_4f.hex_ba.Thm_Formalism_MainNotions_DIV_Proofs_height_bound_of_word_slopes
-- name    : Formalism.MainNotions.DIV.Proofs.height_bound_of_word_slopes
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:41:29.310893+00:00
-- url     : https://prove2.me/theorems/4fba3ffc-57fb-5c4e-9edf-29d5bc8aed6c
-- title:
--   Proofs: height bound of word slopes
-- statement:
--   The Proofs construction uses the height bound of word slopes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/HeightBoundOfComponentBounds.lean#L13-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/SlopeExcess/HeightBoundOfComponentBounds.lean#L13-L37

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_03.hex_d0.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_FamilyStatementOfScaledLemmas
import Definitions.hex_9b.hex_41.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_ConstRankBaseLePolyFourth
import Definitions.hex_69.hex_d6.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_HeightBoundOfComponentBounds
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Proofs
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions

theorem Formalism.MainNotions.DIV.Proofs.height_bound_of_word_slopes (D : D7) (L : SizeData₂ D) (Z : DivX D) (Csz CH : ℝ)
    (hr : ∀ u, 0 < (D.div.Nu u).rank)
    (h : ∀ u, (D.div.Nu u).mu - hExpl6 D L Z Csz u + D.div.RR.muMax ≤ L.sc.x ^ CH * L.sc.b) :
    Formalism.MainNotions.LocalQuadraticParts.FrameNumberBound D L Z Csz CH := by sorry
