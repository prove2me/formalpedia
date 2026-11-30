-- Prove2me | Theorems.hex_cc.hex_b2.Thm_ReciprocityTheory_ChartRestriction_G_TB_betaH_smul_left
-- name    : ReciprocityTheory.ChartRestriction.G.TB.betaH_smul_left
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:07:09.431078+00:00
-- url     : https://prove2.me/theorems/ccb2b056-0948-4ecb-8195-59964230c685
-- title:
--   TB: beta H smul left
-- statement:
--   The TB construction uses the beta H smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/TaylorDiscriminants/WickVanishing/EigenLift.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/TaylorDiscriminants/WickVanishing/EigenLift.lean#L22-L25

import Definitions.hex_9b.hex_18.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_EigenLift
import Definitions.hex_fd.hex_52.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_EigenLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.TB
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ

theorem ReciprocityTheory.ChartRestriction.G.TB.betaH_smul_left {k : Type} [CommRing k] {d : ℕ} (c : k) (ξ η : (Fin d → k) × (Fin d → k)) :
    betaH k (c • ξ) η = c * betaH k ξ η := by sorry
