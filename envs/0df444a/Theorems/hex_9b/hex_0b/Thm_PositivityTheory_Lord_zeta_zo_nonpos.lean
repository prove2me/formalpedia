-- Prove2me | Theorems.hex_9b.hex_0b.Thm_PositivityTheory_Lord_zeta_zo_nonpos
-- name    : PositivityTheory.Lord.zeta_zo_nonpos
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:53:02.520151+00:00
-- url     : https://prove2.me/theorems/9b0bc864-f5ce-58e4-8b25-e2ba5e514864
-- title:
--   Lord: zeta zo nonpos
-- statement:
--   The Lord construction uses the zeta zo nonpos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ZetaEulerProducts/ZetaOrd.lean#L48-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/ZetaEulerProducts/ZetaOrd.lean#L48-L126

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

theorem PositivityTheory.Lord.zeta_zo_nonpos (K : Type) [Field K] [NumberField K] (j : ℤ) (hj : j ≤ 0) :
    ZO (continuedDedekindZeta K) (j : ℂ)
      (nrRealPlaces K * (if Even j then 1 else 0) + nrComplexPlaces K - (if j = 0 then 1 else 0)) := by sorry
