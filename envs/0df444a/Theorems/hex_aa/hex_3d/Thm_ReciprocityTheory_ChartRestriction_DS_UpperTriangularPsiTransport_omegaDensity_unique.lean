-- Prove2me | Theorems.hex_aa.hex_3d.Thm_ReciprocityTheory_ChartRestriction_DS_UpperTriangularPsiTransport_omegaDensity_unique
-- name    : ReciprocityTheory.ChartRestriction.DS.UpperTriangularPsiTransport.omegaDensity_unique
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:34:58.475281+00:00
-- url     : https://prove2.me/theorems/aa3d64ac-8fb5-5c25-8394-30c58f7221c1
-- title:
--   Upper Triangular Psi Transport: omega Density unique
-- statement:
--   The Upper Triangular Psi Transport construction uses the omega Density unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/OmegaDensityUnique.lean#L276-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/OmegaDensityUnique.lean#L276-L281

import Definitions.hex_4b.hex_24.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaDensityMuCDtr
import Definitions.hex_03.hex_76.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_OmegaDensityUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Filter Topology
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
open ReciprocityTheory.ChartRestriction.DS.UpperTriangularPsiTransport
attribute [local instance] ReciprocityTheory.ChartRestriction.DS.UpperTriangularPsiTransport.instTGUpqT
attribute [local instance] ReciprocityTheory.ChartRestriction.DS.UpperTriangularPsiTransport.instBorelUpqT

theorem ReciprocityTheory.ChartRestriction.DS.UpperTriangularPsiTransport.omegaDensity_unique {P Q : ℕ} {μ : Measure (Formalism.BasicNotions.UpqT P Q)} {c c' : ENNReal}
    (h : Formalism.BasicNotions.OmegaDensity μ c) (h' : Formalism.BasicNotions.OmegaDensity μ c') : c = c' := by sorry
