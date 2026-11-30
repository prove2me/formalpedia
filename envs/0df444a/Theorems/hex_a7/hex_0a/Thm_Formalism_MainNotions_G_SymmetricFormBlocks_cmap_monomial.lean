-- Prove2me | Theorems.hex_a7.hex_0a.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_cmap_monomial
-- name    : Formalism.MainNotions.G.SymmetricFormBlocks.cmap_monomial
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T20:31:11.320017+00:00
-- url     : https://prove2.me/theorems/a70a0584-0d4a-5c0c-8ca2-51e5a5bb8793
-- title:
--   Symmetric Form Blocks: cmap monomial
-- statement:
--   The Symmetric Form Blocks construction uses the cmap monomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/CmapMemRestrictSupport.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/CmapMemRestrictSupport.lean#L23-L27

import Definitions.hex_97.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDecompProved
import Definitions.hex_4c.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_StructureSheafH2BaseChange
import Definitions.hex_85.hex_33.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_CmapMemRestrictSupport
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
open MvPolynomial Finset Formalism.MainNotions.G
variable {K L σ : Type} [CommRing K] [CommRing L] (f : K →+ L)

theorem Formalism.MainNotions.G.SymmetricFormBlocks.cmap_monomial (n : σ →₀ ℕ) (c : K) : cmap f (monomial n c) = monomial n (f c) := by sorry
