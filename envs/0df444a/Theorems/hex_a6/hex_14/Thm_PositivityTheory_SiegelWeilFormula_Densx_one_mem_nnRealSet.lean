-- Prove2me | Theorems.hex_a6.hex_14.Thm_PositivityTheory_SiegelWeilFormula_Densx_one_mem_nnRealSet
-- name    : PositivityTheory.SiegelWeilFormula.Densx.one_mem_nnRealSet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:23:01.663038+00:00
-- url     : https://prove2.me/theorems/a614b623-c474-56ff-95fb-24d2a3b6024b
-- title:
--   Densx: one mem nn Real Set
-- statement:
--   The Densx construction uses the one mem nn Real Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelDensities/TprodMemNnRealSet.lean#L22-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelDensities/TprodMemNnRealSet.lean#L22-L22

import Definitions.hex_a1.hex_2b.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelDensities_SWMeasCAll
import Definitions.hex_8e.hex_25.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelDensities_TprodMemNnRealSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Densx
open NumberField IsDedekindDomain Topology Filter

theorem PositivityTheory.SiegelWeilFormula.Densx.one_mem_nnRealSet : (1 : ℂ) ∈ nnRealSet := by sorry
