-- Prove2me | Theorems.hex_80.hex_77.Thm_Formalism_L2_G_Cmp_locWCrit_of
-- name    : Formalism.L2.G.Cmp.locWCrit_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:27:41.175156+00:00
-- url     : https://prove2.me/theorems/80779a5c-874c-58b3-be44-02df3dd7a49e
-- title:
--   Cmp: loc WCrit of
-- statement:
--   The Cmp construction uses the loc WCrit of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/CmpCMemMIff.lean#L148-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/CmpCMemMIff.lean#L148-L149

import Definitions.hex_f3.hex_16.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CmpCMemFunMod
import Definitions.hex_13.hex_16.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_RecThm
import Definitions.hex_e8.hex_f0.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_SpanImageOfSurj
import Definitions.hex_b7.hex_74.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CmpCMemMIff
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
open Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
variable {D : D7} {X : Formalism.L2.Herm.Herm0 D}

theorem Formalism.L2.G.Cmp.locWCrit_of (T : ∀ u : D.what₂.Word, Forms0 D u) (h : LocWBack T) : LocWCrit T := by sorry
