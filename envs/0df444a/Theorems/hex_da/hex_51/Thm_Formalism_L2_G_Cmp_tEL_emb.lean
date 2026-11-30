-- Prove2me | Theorems.hex_da.hex_51.Thm_Formalism_L2_G_Cmp_tEL_emb
-- name    : Formalism.L2.G.Cmp.tEL_emb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T17:14:44.629157+00:00
-- url     : https://prove2.me/theorems/da519fa2-dc83-4ba1-8969-cfdc4f1ba48a
-- title:
--   Cmp: t EL emb
-- statement:
--   The Cmp construction uses the t EL emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/TiedRec.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/TiedRec.lean#L21-L26

import Definitions.hex_2a.hex_37.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ValRat
import Definitions.hex_29.hex_59.Def_Formalism_LocalToGlobal_HermitianForms_RankEqFirstLevel
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_d8.hex_bc.Def_Formalism_LocalToGlobal_HermitianColumns_BaseModelLevelEq
import Definitions.hex_d2.hex_71.Def_Formalism_LocalRingCardinality_DataLatDefs
import Definitions.hex_bf.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_TiedRec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.G.Cmp.tEL_emb (D : D7) (τ : D.what₂.Tau) (x : D.host.E) : D.what₂.embLL (tEL D τ x) = embT D τ x := by sorry
