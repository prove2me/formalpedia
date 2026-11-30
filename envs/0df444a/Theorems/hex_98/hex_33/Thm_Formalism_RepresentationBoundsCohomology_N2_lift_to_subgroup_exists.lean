-- Prove2me | Theorems.hex_98.hex_33.Thm_Formalism_RepresentationBoundsCohomology_N2_lift_to_subgroup_exists
-- name    : Formalism.RepresentationBoundsCohomology.N2.lift_to_subgroup_exists
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T19:54:22.768802+00:00
-- url     : https://prove2.me/theorems/98337e41-e5af-5c89-984c-9f1fac7a3e19
-- title:
--   N2: lift to subgroup exists
-- statement:
--   The N2 construction uses the lift to subgroup exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/GrothendieckTopDegree.lean#L11-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/ExtensionCocycleProofs/GrothendieckTopDegree.lean#L11-L41

import Definitions.hex_e2.hex_3d.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_StatementTop
import Definitions.hex_d7.hex_b4.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_MemSpanOfFrobeniusMemSpan
import Definitions.hex_3a.hex_19.Def_Formalism_CoboundaryTransfers_WachBridges
import Definitions.hex_e8.hex_18.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_GrothendieckTopDegree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
open Polynomial Formalism.CoboundaryTransfers

theorem Formalism.RepresentationBoundsCohomology.N2.lift_to_subgroup_exists : StatLiftSub := by sorry
