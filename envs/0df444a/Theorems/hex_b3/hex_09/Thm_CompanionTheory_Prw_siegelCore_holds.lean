-- Prove2me | Theorems.hex_b3.hex_09.Thm_CompanionTheory_Prw_siegelCore_holds
-- name    : CompanionTheory.Prw.siegelCore_holds
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T11:11:02.290905+00:00
-- url     : https://prove2.me/theorems/b309849e-b498-51f7-b9ea-d822b11137f9
-- title:
--   Prw: siegel Core holds
-- statement:
--   The Prw construction uses the siegel Core holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PadicUnitaryWeights/UnitarySiegelSets/SiegelSetUnitaryHolds.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PadicUnitaryWeights/UnitarySiegelSets/SiegelSetUnitaryHolds.lean#L9-L10

import Mathlib
import Definitions.hex_69.hex_0f.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_SiegelPar
import Definitions.hex_5a.hex_1f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_PlaneStrongApproxGeneratorImports
import Definitions.hex_e0.hex_1b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_BlockTriangularMemMinimalParabolic
import Definitions.hex_e5.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SiegelSetUnitary
import Definitions.hex_fd.hex_37.Def_CompanionTheory_AutomorphicTheory_PadicUnitaryWeights_UnitarySiegelSets_SiegelSetUnitaryHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.Prw

theorem CompanionTheory.Prw.siegelCore_holds : CompanionTheory.ThKR.SiegelCore := by sorry
