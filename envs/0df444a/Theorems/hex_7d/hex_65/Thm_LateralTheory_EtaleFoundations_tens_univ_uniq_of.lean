-- Prove2me | Theorems.hex_7d.hex_65.Thm_LateralTheory_EtaleFoundations_tens_univ_uniq_of
-- name    : LateralTheory.EtaleFoundations.tens_univ_uniq_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:30:57.168136+00:00
-- url     : https://prove2.me/theorems/7d65c9c6-1038-5687-9064-515e35beafff
-- title:
--   Etale Foundations: tens univ uniq of
-- statement:
--   The Etale Foundations construction uses the tens univ uniq of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwpairTensUnivPf.lean#L62-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TwpairTensUnivPf.lean#L62-L69

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_51.hex_61.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistCupPairingOfTensorAndResolutionPro
import Definitions.hex_80.hex_2c.Def_Development_EtaleCohomology_TateTwists_EtaleTensorTripleProductLeibnizOfSeparated
import Definitions.hex_ad.hex_b2.Def_Development_EtaleCohomology_TateTwists_TensorLocallyBijectiveHolds
import Definitions.hex_0c.hex_f0.Def_Development_EtaleCohomology_TateTwists_TwpairTensUnivPf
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

theorem LateralTheory.EtaleFoundations.tens_univ_uniq_of (hsep : LateralTheory.EtaleFoundations.EtaleTensorTripleProductLeibnizSeparated.SecSep) : twpair_tens_univ_uniq := by sorry
