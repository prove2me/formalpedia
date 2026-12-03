-- Prove2me | Theorems.hex_b8.hex_b5.Thm_Formalism_L2_Herm_FullTied_base_model_level_eq
-- name    : Formalism.L2.Herm.FullTied.base_model_level_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T05:29:33.79615+00:00
-- url     : https://prove2.me/theorems/b8b5ed98-ec90-5485-8cd3-116beb2332cc
-- title:
--   Full Tied: base model level eq
-- statement:
--   The Full Tied construction uses the base model level eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianColumns/BaseModelLevelEq.lean#L20-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianColumns/BaseModelLevelEq.lean#L20-L20

import Definitions.hex_f1.hex_3c.Def_Formalism_LocalToGlobal_HermitianColumns_ColsHerm
import Definitions.hex_d8.hex_bc.Def_Formalism_LocalToGlobal_HermitianColumns_BaseModelLevelEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Herm
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.L2.Herm.FullTied.base_model_level_eq {D : D7} (X : FullTied D) : X.to0.lev0 = X.base.lev0 := by sorry
