-- Prove2me | Theorems.hex_80.hex_fd.Thm_LateralTheory_EtaleFoundations_t_twpair_ex_of
-- name    : LateralTheory.EtaleFoundations.t_twpair_ex_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:31:53.376951+00:00
-- url     : https://prove2.me/theorems/80fdc18d-249e-5853-9807-7d46adec81d9
-- title:
--   Etale Foundations: t twpair ex of
-- statement:
--   The Etale Foundations construction uses the t twpair ex of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TTwpairExPf.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/TTwpairExPf.lean#L14-L16

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_f0.hex_d1.Def_Development_EtaleCohomology_TateTwists_EtaleTwistedCupAssocOfTwistedPairingExistsAssoc
import Definitions.hex_b7.hex_b5.Def_Development_EtaleCohomology_TateTwists_TTwpairExPf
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

theorem LateralTheory.EtaleFoundations.t_twpair_ex_of (htw : EtaleTateTwistCupPairingExistsAndCupUnique) : t_twpair_ex := by sorry
