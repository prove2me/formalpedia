-- Prove2me | Theorems.hex_aa.hex_51.Thm_Formalism_ExponentWindows_coprimeRat_prod_left
-- name    : Formalism.ExponentWindows.coprimeRat_prod_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:51:44.13122+00:00
-- url     : https://prove2.me/theorems/aa517d65-6d7e-4272-899c-da0dfcf1bc8b
-- title:
--   Exponent Windows: coprime Rat prod left
-- statement:
--   The Exponent Windows construction uses the coprime Rat prod left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/DescentEstimateDownUp.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/DescentEstimateDownUp.lean#L40-L44

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_f0.hex_f7.Def_Formalism_GaussValuationBounds_GaussValueContraction_PhiIterXProof
import Definitions.hex_01.hex_e7.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_DescentEstimateDownUp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
variable {O : Type} [CommRing O]

theorem Formalism.ExponentWindows.coprimeRat_prod_left {ϖ : O} {ι : Type} (S : Finset ι) (f : ι → PowerSeries O)
    {q : PowerSeries O} (h : ∀ s ∈ S, CoprimeRat ϖ (f s) q) :
    CoprimeRat ϖ (∏ s ∈ S, f s) q := by sorry
