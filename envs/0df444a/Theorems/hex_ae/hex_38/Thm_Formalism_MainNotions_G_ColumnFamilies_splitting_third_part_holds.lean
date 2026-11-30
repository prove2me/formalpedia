-- Prove2me | Theorems.hex_ae.hex_38.Thm_Formalism_MainNotions_G_ColumnFamilies_splitting_third_part_holds
-- name    : Formalism.MainNotions.G.ColumnFamilies.splitting_third_part_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:05:07.628972+00:00
-- url     : https://prove2.me/theorems/ae38ddc6-51dc-568d-be59-758ad96b182f
-- title:
--   Column Families: splitting third part holds
-- statement:
--   The Column Families construction uses the splitting third part holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SplittingThirdPartHolds.lean#L12-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SplittingThirdPartHolds.lean#L12-L15

import Definitions.hex_64.hex_51.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissiblePolynomialBasisProv
import Definitions.hex_f9.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissibleWordBasis
import Definitions.hex_3e.hex_6e.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmFourteen
import Definitions.hex_21.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissibleExternalProduct
import Definitions.hex_8a.hex_4f.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_e7.hex_32.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SplittingThirdPartHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.G.GLWeightTheory

theorem Formalism.MainNotions.G.ColumnFamilies.splitting_third_part_holds (D : Formalism.BasicNotions.D7) : DefiniteRankOne D := by sorry
