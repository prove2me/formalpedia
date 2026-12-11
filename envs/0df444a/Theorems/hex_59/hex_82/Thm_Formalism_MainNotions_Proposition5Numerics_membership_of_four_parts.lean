-- Prove2me | Theorems.hex_59.hex_82.Thm_Formalism_MainNotions_Proposition5Numerics_membership_of_four_parts
-- name    : Formalism.MainNotions.Proposition5Numerics.membership_of_four_parts
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T15:35:23.804486+00:00
-- url     : https://prove2.me/theorems/5982d452-011a-5674-b7ed-01b250cbe260
-- title:
--   Proposition5 Numerics: membership of four parts
-- statement:
--   The Proposition5 Numerics construction uses the membership of four parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembTop.lean#L137-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembTop.lean#L137-L145

import Definitions.hex_1b.hex_88.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ExistsMapOfCoefGe
import Definitions.hex_df.hex_92.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LeOfOneLeMul
import Definitions.hex_18.hex_75.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData

theorem Formalism.MainNotions.Proposition5Numerics.membership_of_four_parts (hDec : RestDecG) (hAlg : RestAlgG) (hDeg : RestDegG) (hLab : RestLabG)
    (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) : RestMemb D CLa Ck Crk Cdeg := by sorry
