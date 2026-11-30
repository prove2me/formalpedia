-- Prove2me | Theorems.hex_54.hex_70.Thm_Formalism_RepresentationBoundsCohomology_N2_lagrange_and_w_all
-- name    : Formalism.RepresentationBoundsCohomology.N2.lagrange_and_w_all
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T05:44:35.808384+00:00
-- url     : https://prove2.me/theorems/5470a130-0f4a-46a7-b36f-d9f69552db6e
-- title:
--   N2: lagrange and w all
-- statement:
--   The N2 construction uses the lagrange and w all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/DualWByLettersExtended.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/DualWByLettersExtended.lean#L18-L19

import Definitions.hex_6c.hex_b7.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_EtaleClosedPointLiftsSimpleRootsMonic
import Definitions.hex_90.hex_b7.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_Letters
import Definitions.hex_6b.hex_2d.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_UnitLemmaPrimeExtensionHolds
import Definitions.hex_be.hex_1e.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_SumVal
import Definitions.hex_c8.hex_7d.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_SizeBoundSecondCase
import Definitions.hex_0e.hex_9e.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_ResidueSeriesExpansionHolds
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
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

theorem Formalism.RepresentationBoundsCohomology.N2.lagrange_and_w_all : StatLagrange ∧ StatLagrangeKill ∧ StatWB ∧ StatWA ∧ StatWA0 := by sorry
