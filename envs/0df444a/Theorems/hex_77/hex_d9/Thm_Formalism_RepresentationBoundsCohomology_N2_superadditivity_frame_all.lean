-- Prove2me | Theorems.hex_77.hex_d9.Thm_Formalism_RepresentationBoundsCohomology_N2_superadditivity_frame_all
-- name    : Formalism.RepresentationBoundsCohomology.N2.superadditivity_frame_all
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:08:30.054192+00:00
-- url     : https://prove2.me/theorems/77d973e6-1787-5ed3-b40d-024648a44240
-- title:
--   N2: superadditivity frame all
-- statement:
--   The N2 construction uses the superadditivity frame all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/DualWByLettersExtended.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/LagrangeExtensionCocycles/DualWByLettersExtended.lean#L27-L28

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

theorem Formalism.RepresentationBoundsCohomology.N2.superadditivity_frame_all : StatASuper ∧ StatFrameInv ∧ StatSigJNum := by sorry
