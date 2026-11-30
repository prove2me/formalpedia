-- Prove2me | Theorems.hex_c2.hex_4f.Thm_LateralTheory_EtaleFoundations_etale_simplicial_chains_cochain_mk_of_compatible_sections
-- name    : LateralTheory.EtaleFoundations.etale_simplicial_chains_cochain_mk_of_compatible_sections
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:44:39.919049+00:00
-- url     : https://prove2.me/theorems/c24f3bce-f40a-5b86-a2fb-4553f00941e1
-- title:
--   Etale Foundations: etale simplicial chains cochain mk of compatible sections
-- statement:
--   The Etale Foundations construction uses the etale simplicial chains cochain mk of compatible sections property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSimplicialChainsCochainMkOfCompatibleSectio.lean#L69-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSimplicialChainsCochainMkOfCompatibleSectio.lean#L69-L74

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_c7.hex_f0.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialCochainExistsFromNaturalSections
import Definitions.hex_17.hex_9d.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialChainsCochainMkOfCompatibleSectio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.MkPf

theorem LateralTheory.EtaleFoundations.etale_simplicial_chains_cochain_mk_of_compatible_sections : EtaleSimplicialCochainExistsFromNaturalSections := by sorry
