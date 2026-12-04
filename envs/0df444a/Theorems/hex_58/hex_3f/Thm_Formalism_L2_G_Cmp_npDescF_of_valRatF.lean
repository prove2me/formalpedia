-- Prove2me | Theorems.hex_58.hex_3f.Thm_Formalism_L2_G_Cmp_npDescF_of_valRatF
-- name    : Formalism.L2.G.Cmp.npDescF_of_valRatF
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:34:06.690966+00:00
-- url     : https://prove2.me/theorems/583f963e-704e-5597-938a-9a41a6c43ef2
-- title:
--   Cmp: np Desc F of val Rat F
-- statement:
--   The Cmp construction uses the np Desc F of val Rat F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/NpDescFOfValRatF.lean#L12-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/NpDescFOfValRatF.lean#L12-L16

import Definitions.hex_ad.hex_b9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NpDescOfValRat
import Definitions.hex_bf.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_TiedRec
import Definitions.hex_47.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCountTheoremWithConstants
import Definitions.hex_20.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NpDescFOfValRatF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms

theorem Formalism.L2.G.Cmp.npDescF_of_valRatF {eps : ℝ} (Fm : FamP eps) (h : ValRatF Fm) : NPDescF Fm := by sorry
