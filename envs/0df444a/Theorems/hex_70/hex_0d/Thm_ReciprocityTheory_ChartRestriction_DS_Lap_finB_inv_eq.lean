-- Prove2me | Theorems.hex_70.hex_0d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_finB_inv_eq
-- name    : ReciprocityTheory.ChartRestriction.DS.Lap.finB_inv_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T14:34:37.458551+00:00
-- url     : https://prove2.me/theorems/700d4477-0785-518b-a918-a4d14e667b92
-- title:
--   Lap: fin B inv eq
-- statement:
--   The Lap construction uses the fin B inv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/CayleyConjInvMemHermitianGroup.lean#L94-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/LaplaceEstimates/CayleyConjInvMemHermitianGroup.lean#L94-L100

import Definitions.hex_02.hex_a3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_PsiDatumStatement
import Definitions.hex_ae.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_OneLeGN
import Definitions.hex_c0.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IntegrVGA
import Definitions.hex_fb.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IntegrableOfDecayVG
import Definitions.hex_c1.hex_a5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_CayleyConjInvMemHermitianGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap

theorem ReciprocityTheory.ChartRestriction.DS.Lap.finB_inv_eq {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {g : Mat k r} (hg : g ∈ UJset ε) :
    g⁻¹ = Formalism.REAL.Jm ε * gᴴ * Formalism.REAL.Jm ε := by sorry
