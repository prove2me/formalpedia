-- Prove2me | Theorems.hex_d3.hex_bf.Thm_Formalism_MainNotions_Proposition5Numerics_proposition5_of_three_parts
-- name    : Formalism.MainNotions.Proposition5Numerics.proposition5_of_three_parts
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-09T19:10:26.538676+00:00
-- url     : https://prove2.me/theorems/d3bf88d6-d326-5863-89bc-55ddbe0c8293
-- title:
--   Proposition5 Numerics: proposition5 of three parts
-- statement:
--   The Proposition5 Numerics construction uses the proposition5 of three parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/Proposition5OfThreeParts.lean#L176-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/Proposition5OfThreeParts.lean#L176-L189

import Definitions.hex_bc.hex_66.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_DecompositionOfThreeParts
import Definitions.hex_ae.hex_21.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_Proposition5OfThreeParts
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

theorem Formalism.MainNotions.Proposition5Numerics.proposition5_of_three_parts (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) (hP : RestPick D CLa Ck Crk Cdeg)
    (hM : RestMemb D CLa Ck Crk Cdeg) (hN : RestNum D CLa Ck Crk Cdeg) : Proposition5Gram D CLa Ck Crk Cdeg 26 2 24 60 := by sorry
