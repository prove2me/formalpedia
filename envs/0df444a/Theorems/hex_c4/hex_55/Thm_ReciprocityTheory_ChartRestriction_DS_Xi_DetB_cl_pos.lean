-- Prove2me | Theorems.hex_c4.hex_55.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_DetB_cl_pos
-- name    : ReciprocityTheory.ChartRestriction.DS.Xi.DetB.cl_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T09:48:03.856037+00:00
-- url     : https://prove2.me/theorems/c455fe3b-3970-4b89-8313-b70dc2e1f7e9
-- title:
--   Det B: cl pos
-- statement:
--   The Det B construction uses the cl pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TailIntegrals/HermitianLiftIdentities.lean#L74-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/TailIntegrals/HermitianLiftIdentities.lean#L74-L76

import Definitions.hex_40.hex_89.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_LinIndToLp
import Definitions.hex_ea.hex_b4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_HermitianLiftIdentities
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ENNReal NNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Xi ReciprocityTheory.ChartRestriction.DS.Xi.DetB
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2

theorem ReciprocityTheory.ChartRestriction.DS.Xi.DetB.cl_pos (k r : ℕ) (l : Fin (r + 1)) : 0 < cl k r l := by sorry
