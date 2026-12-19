-- Prove2me | Theorems.hex_d9.hex_97.Thm_LocalGlobalAboveLAlt_temperedness_transfer_holds
-- name    : LocalGlobalAboveLAlt.temperedness_transfer_holds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:28:24.337228+00:00
-- url     : https://prove2.me/theorems/d99764ae-8512-57ff-b378-11296dd08e8b
-- title:
--   Local Global Above LAlt: temperedness transfer holds
-- statement:
--   The Local Global Above LAlt construction uses the temperedness transfer holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/LocalGlobalCompatibilityHolds.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/LocalGlobalCompatibility/TemperedLocalGlobal/LocalGlobalCompatibilityHolds.lean#L12-L14

import Definitions.hex_40.hex_e9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_TemperednessTransferOfLift
import Definitions.hex_3f.hex_ec.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_WeilGroupRestriction_IwahoriBaseChangeOfWbcOfLocalLanglandsGL
import Definitions.hex_6d.hex_ab.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalCompatibilityHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LocalGlobalAboveLAlt
open PositivityTheory.Pf1.CLGD.K

theorem LocalGlobalAboveLAlt.temperedness_transfer_holds (hW : WBC) (hG : GlobalTheory.Published.GaloisRepOfPolarizedCuspidal) (hB : GlobalTheory.Published.DeRhamPotSemistable)
    (hL : GlobalTheory.Published.LocalLanglandsGL) (hJ : GlobalTheory.Published.JacquetShalikaRigidity) : TemperednessTransfer := by sorry
