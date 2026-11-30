-- Prove2me | Theorems.hex_ba.hex_e7.Thm_ReciprocityTheory_ChartRestriction_DS_UpperTriangularPsiTransport_isOmegaLeb_unique
-- name    : ReciprocityTheory.ChartRestriction.DS.UpperTriangularPsiTransport.isOmegaLeb_unique
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:34:58.718405+00:00
-- url     : https://prove2.me/theorems/bae72140-dd39-54ac-b1f5-9cfc56cf5920
-- title:
--   Upper Triangular Psi Transport: is Omega Leb unique
-- statement:
--   The Upper Triangular Psi Transport construction uses the is Omega Leb unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/OmegaDensityUnique.lean#L216-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/HaarVolumes/OmegaDensityUnique.lean#L216-L274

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

theorem ReciprocityTheory.ChartRestriction.DS.UpperTriangularPsiTransport.isOmegaLeb_unique {P Q : ℕ} (lam lam' : Measure (Formalism.BasicNotions.lieU P Q)) (h : Formalism.BasicNotions.IsOmegaLeb lam)
    (h' : Formalism.BasicNotions.IsOmegaLeb lam') : lam = lam' := by sorry
