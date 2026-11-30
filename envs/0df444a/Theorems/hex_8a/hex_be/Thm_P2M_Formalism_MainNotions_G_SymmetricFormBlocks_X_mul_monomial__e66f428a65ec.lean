-- Prove2me | Theorems.hex_8a.hex_be.Thm_P2M_Formalism_MainNotions_G_SymmetricFormBlocks_X_mul_monomial__e66f428a65ec
-- name    : P2M_Formalism_MainNotions_G_SymmetricFormBlocks_X_mul_monomial__e66f428a65ec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:03:54.160127+00:00
-- url     : https://prove2.me/theorems/8abeacfc-9855-5f43-97a9-d47ff7c5541e
-- title:
--   P2 M Formalism Main Notions G Symmetric Form Blocks X mul monomial  e66f428a65ec: P2 M Formalism Main Notions G Symmetric Form Blocks X mul monomial  e66f428a65ec
-- statement:
--   The P2 M Formalism Main Notions G Symmetric Form Blocks X mul monomial  e66f428a65ec construction uses the P2 M Formalism Main Notions G Symmetric Form Blocks X mul monomial  e66f428a65ec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/CmapMemRestrictSupport.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/CmapMemRestrictSupport.lean#L34-L36

import Definitions.hex_97.hex_b2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_RestDecompProved
import Definitions.hex_4c.hex_90.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_StructureSheafH2BaseChange
import Definitions.hex_85.hex_33.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_CmapMemRestrictSupport
import Theorems.hex_1f.hex_e6.Thm_P2M_Formalism_GM_FrozenVariableComponents_X_mul_monomial__a165fb611689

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

theorem P2M_Formalism_MainNotions_G_SymmetricFormBlocks_X_mul_monomial__e66f428a65ec (v : σ) (n : σ →₀ ℕ) (c : K) :
    (X v : MvPolynomial σ K) * monomial n c = monomial (Finsupp.single v 1 + n) c := by sorry

alias «Formalism».«MainNotions».«G».«SymmetricFormBlocks».«X_mul_monomial'» := P2M_Formalism_MainNotions_G_SymmetricFormBlocks_X_mul_monomial__e66f428a65ec
