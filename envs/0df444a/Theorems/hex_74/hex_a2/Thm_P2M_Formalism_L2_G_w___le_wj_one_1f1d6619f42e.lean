-- Prove2me | Theorems.hex_74.hex_a2.Thm_P2M_Formalism_L2_G_w___le_wj_one_1f1d6619f42e
-- name    : P2M_Formalism_L2_G_w___le_wj_one_1f1d6619f42e
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:01:24.408937+00:00
-- url     : https://prove2.me/theorems/74a20638-57c9-5240-9d47-e46472795b6b
-- title:
--   P2 M Formalism L2 G w   le wj one 1f1d6619f42e: P2 M Formalism L2 G w   le wj one 1f1d6619f42e
-- statement:
--   The P2 M Formalism L2 G w   le wj one 1f1d6619f42e construction uses the P2 M Formalism L2 G w   le wj one 1f1d6619f42e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/WLeWjOne.lean#L116-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/WLeWjOne.lean#L116-L128

import Definitions.hex_b6.hex_38.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_CloudBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_82.hex_ac.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_WLeWjOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField Formalism.MainNotions.G Formalism.FrobeniusOrbits
open Formalism Formalism.L2 Formalism.L2.G

theorem P2M_Formalism_L2_G_w___le_wj_one_1f1d6619f42e {D : D7} (L : SizeData₂ D) (τ : D.what₂.Tau) : L.sc.w'' D.R.n ≤ wj D 1 τ := by sorry

alias «Formalism».«L2».«G».«w''_le_wj_one» := P2M_Formalism_L2_G_w___le_wj_one_1f1d6619f42e
