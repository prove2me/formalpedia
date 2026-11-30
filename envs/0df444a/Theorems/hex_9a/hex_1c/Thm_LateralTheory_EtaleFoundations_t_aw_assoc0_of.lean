-- Prove2me | Theorems.hex_9a.hex_1c.Thm_LateralTheory_EtaleFoundations_t_aw_assoc0_of
-- name    : LateralTheory.EtaleFoundations.t_aw_assoc0_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:31:31.186541+00:00
-- url     : https://prove2.me/theorems/9a1c5d94-2cf7-51ad-940c-43a23a8ea96c
-- title:
--   Etale Foundations: t aw assoc0 of
-- statement:
--   The Etale Foundations construction uses the t aw assoc0 of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TAwAssoc0Of.lean#L38-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TAwAssoc0Of.lean#L38-L83

import Definitions.hex_42.hex_32.Def_Development_EtaleCohomology_TateTwists_EtaleCochainCupAssocOfCupSpecAndAlexanderWhitney
import Definitions.hex_a5.hex_4e.Def_Development_EtaleCohomology_TateTwists_EtaleCochainEvaluationLinear
import Definitions.hex_f0.hex_bb.Def_Development_EtaleCohomology_TateTwists_EtaleSimplexSubfaceComposition
import Definitions.hex_d1.hex_df.Def_Development_EtaleCohomology_TateTwists_TAwAssoc0Of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations
variable {R : Type} [CommRing R]

theorem LateralTheory.EtaleFoundations.t_aw_assoc0_of (hev : EtaleCochainEvaluationLinear) (hsub : EtaleSimplexSubfaceComposition) : t_aw_assoc0 := by sorry
