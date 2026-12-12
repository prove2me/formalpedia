-- Prove2me | Theorems.hex_5c.hex_91.Thm_Formalism_MainNotions_Proposition5Numerics_restDdG_holds
-- name    : Formalism.MainNotions.Proposition5Numerics.restDdG_holds
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-11T05:47:32.912492+00:00
-- url     : https://prove2.me/theorems/5c91556d-e6da-5375-989b-bf2a812b191e
-- title:
--   Proposition5 Numerics: rest Dd G holds
-- statement:
--   The Proposition5 Numerics construction uses the rest Dd G holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembDd.lean#L227-L429
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembDd.lean#L227-L429

import Definitions.hex_c3.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_RestValBdG
import Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd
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
open DdG

theorem Formalism.MainNotions.Proposition5Numerics.restDdG_holds : RestDdG := by sorry
