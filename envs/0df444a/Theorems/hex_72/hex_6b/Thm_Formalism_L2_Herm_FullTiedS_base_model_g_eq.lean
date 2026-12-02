-- Prove2me | Theorems.hex_72.hex_6b.Thm_Formalism_L2_Herm_FullTiedS_base_model_g_eq
-- name    : Formalism.L2.Herm.FullTiedS.base_model_g_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T11:17:05.879747+00:00
-- url     : https://prove2.me/theorems/726bfc96-eb3e-589c-98f0-7caf26a4c588
-- title:
--   Full Tied S: base model g eq
-- statement:
--   The Full Tied S construction uses the base model g eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianColumns/FullSym.lean#L219-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianColumns/FullSym.lean#L219-L219

import Definitions.hex_f8.hex_85.Def_Formalism_LocalToGlobal_HermitianColumns_StarConj
import Definitions.hex_65.hex_98.Def_Formalism_LocalToGlobal_HermitianColumns_SymAll
import Definitions.hex_d8.hex_bc.Def_Formalism_LocalToGlobal_HermitianColumns_BaseModelLevelEq
import Definitions.hex_b0.hex_ea.Def_Formalism_LocalToGlobal_HermitianColumns_FullSym
import Theorems.hex_ca.hex_7d.Thm_Formalism_L2_Herm_FullTied_base_model_g_eq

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

theorem Formalism.L2.Herm.FullTiedS.base_model_g_eq {D : D7} (X : FullTiedS D) : X.to0.g = X.g := by sorry
