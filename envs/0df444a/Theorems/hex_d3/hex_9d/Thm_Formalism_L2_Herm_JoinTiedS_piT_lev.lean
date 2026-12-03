-- Prove2me | Theorems.hex_d3.hex_9d.Thm_Formalism_L2_Herm_JoinTiedS_piT_lev
-- name    : Formalism.L2.Herm.JoinTiedS.piT_lev
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T06:52:31.206755+00:00
-- url     : https://prove2.me/theorems/d39de3ab-f5ae-50c6-9817-f4a318e83605
-- title:
--   Join Tied S: pi T lev
-- statement:
--   The Join Tied S construction uses the pi T lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianColumns/FullSym.lean#L137-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianColumns/FullSym.lean#L137-L140

import Definitions.hex_f8.hex_85.Def_Formalism_LocalToGlobal_HermitianColumns_StarConj
import Definitions.hex_65.hex_98.Def_Formalism_LocalToGlobal_HermitianColumns_SymAll
import Definitions.hex_d8.hex_bc.Def_Formalism_LocalToGlobal_HermitianColumns_BaseModelLevelEq
import Definitions.hex_b0.hex_ea.Def_Formalism_LocalToGlobal_HermitianColumns_FullSym
import Theorems.hex_42.hex_e8.Thm_Formalism_L2_Herm_JoinTied_piT_lev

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

theorem Formalism.L2.Herm.JoinTiedS.piT_lev {D : D7} {X : FullTiedS D} {lev : LevelData D} {eX : ErrX D} {Gt : GatTies D}
    (J : JoinTiedS X lev eX Gt) : PiTLevel D lev eX := by sorry
