-- Prove2me | Theorems.hex_90.hex_4a.Thm_Formalism_L2_Herm_FullTied_one_chart_model_base_eq
-- name    : Formalism.L2.Herm.FullTied.one_chart_model_base_eq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:36:09.411766+00:00
-- url     : https://prove2.me/theorems/904a4811-ea7c-50fa-a1da-7309cdfd3b3d
-- title:
--   Full Tied: one chart model base eq
-- statement:
--   The Full Tied construction uses the one chart model base eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianColumns/FullSym.lean#L221-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianColumns/FullSym.lean#L221-L221

import Definitions.hex_f8.hex_85.Def_Formalism_LocalToGlobal_HermitianColumns_StarConj
import Definitions.hex_65.hex_98.Def_Formalism_LocalToGlobal_HermitianColumns_SymAll
import Definitions.hex_d8.hex_bc.Def_Formalism_LocalToGlobal_HermitianColumns_BaseModelLevelEq
import Definitions.hex_b0.hex_ea.Def_Formalism_LocalToGlobal_HermitianColumns_FullSym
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

theorem Formalism.L2.Herm.FullTied.one_chart_model_base_eq {D : D7} (X : FullTied D) : X.toS.to0 = X.to0 := by sorry
