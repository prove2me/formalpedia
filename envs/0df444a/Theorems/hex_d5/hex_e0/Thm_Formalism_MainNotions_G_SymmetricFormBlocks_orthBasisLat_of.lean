-- Prove2me | Theorems.hex_d5.hex_e0.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_orthBasisLat_of
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.orthBasisLat_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T12:20:23.658613+00:00
-- url     : https://prove2.me/theorems/d5e0543b-93ba-5334-a631-56872c61947c
-- title:
--   Symmetric Form Blocks: orth Basis Lat of
-- statement:
--   The Symmetric Form Blocks construction uses the orth Basis Lat of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/OrthBasisLatOf.lean#L31-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/OrthBasisLatOf.lean#L31-L69

import Definitions.hex_07.hex_ac.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_OrthCountOf
import Definitions.hex_23.hex_ac.Def_Lemmata_B1962s_FreeLat
import Definitions.hex_b0.hex_e7.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_OrthBasisLatOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial

theorem Formalism.MainNotions.G.SymmetricFormBlocks.orthBasisLat_of (hF : FreeLat) (hS : OrthSplit) : OrthBasisLat := by sorry
