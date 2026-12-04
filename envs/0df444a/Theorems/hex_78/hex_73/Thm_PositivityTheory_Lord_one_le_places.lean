-- Prove2me | Theorems.hex_78.hex_73.Thm_PositivityTheory_Lord_one_le_places
-- name    : PositivityTheory.Lord.one_le_places
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:42:50.470709+00:00
-- url     : https://prove2.me/theorems/78733189-73b4-5557-9b4c-c45cbc0898f2
-- title:
--   Lord: one le places
-- statement:
--   The Lord construction uses the one le places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ZetaEulerProducts/ZetaOrd.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ZetaEulerProducts/ZetaOrd.lean#L43-L46

import Definitions.hex_ae.hex_67.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ZetaEulerProducts_InvGammaRZo
import Definitions.hex_31.hex_cd.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ZetaEulerProducts_SummablePrimesRpow
import Definitions.hex_9e.hex_0e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ZetaEulerProducts_ZetaOrd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Complex NumberField InfinitePlace
open scoped Real
open PositivityTheory PositivityTheory.Lord
open GroundTheory.Global

theorem PositivityTheory.Lord.one_le_places (K : Type) [Field K] [NumberField K] : 1 ≤ nrRealPlaces K + nrComplexPlaces K := by sorry
