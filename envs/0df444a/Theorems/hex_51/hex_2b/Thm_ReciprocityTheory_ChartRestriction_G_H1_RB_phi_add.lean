-- Prove2me | Theorems.hex_51.hex_2b.Thm_ReciprocityTheory_ChartRestriction_G_H1_RB_phi_add
-- name    : ReciprocityTheory.ChartRestriction.G.H1.RB.phi_add
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T13:45:31.767834+00:00
-- url     : https://prove2.me/theorems/512b2d88-39e7-4ccf-a99d-8f0cf1eb8979
-- title:
--   RB: phi add
-- statement:
--   The RB construction uses the phi add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FirstCohomology/IndepOfFlag.lean#L81-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/FirstCohomology/IndepOfFlag.lean#L81-L82

import Definitions.hex_13.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ReducedBasisStatement
import Definitions.hex_27.hex_48.Def_ReciprocityTheory_ReducedBases_LatticeReduction
import Definitions.hex_90.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_IndepOfFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.H1.RB
open Finset InnerProductSpace Submodule Module ReciprocityTheory.ReducedBases.T2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {d : ℕ} (u : Fin d → E) (k : Fin d)

theorem ReciprocityTheory.ChartRestriction.G.H1.RB.phi_add (x y : E) : phi u k (x + y) = phi u k x + phi u k y := by sorry
