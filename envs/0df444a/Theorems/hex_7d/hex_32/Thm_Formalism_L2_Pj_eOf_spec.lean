-- Prove2me | Theorems.hex_7d.hex_32.Thm_Formalism_L2_Pj_eOf_spec
-- name    : Formalism.L2.Pj.eOf_spec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T09:09:22.569811+00:00
-- url     : https://prove2.me/theorems/7d327a8d-d947-5fb1-867f-4f166c328c69
-- title:
--   Pj: e Of spec
-- statement:
--   The Pj construction uses the e Of spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ExistsParameterConditions.lean#L164-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/ExistsParameterConditions.lean#L164-L169

import Definitions.hex_ea.hex_74.Def_Formalism_LocalToGlobal_ProjectiveLattices_PartitionExtendByZeroAntitone
import Definitions.hex_94.hex_f6.Def_Formalism_LocalToGlobal_ProjectiveLattices_HalfOneAddSqrtNegIsIntegral
import Definitions.hex_4a.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushInvertible
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem Formalism.L2.Pj.eOf_spec (D : D7) (hF : OFull D) (x : 𝓞 (FO D)) :
    D.what₂.embLL (D.what₂.OtoLL (eOf D hF x)) = ((x : FO D) : ℂ) := by sorry
