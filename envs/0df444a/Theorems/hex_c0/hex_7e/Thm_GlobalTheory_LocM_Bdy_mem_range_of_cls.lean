-- Prove2me | Theorems.hex_c0.hex_7e.Thm_GlobalTheory_LocM_Bdy_mem_range_of_cls
-- name    : GlobalTheory.LocM.Bdy.mem_range_of_cls
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:38:54.589524+00:00
-- url     : https://prove2.me/theorems/c07e5d98-60d5-58dd-9085-8a2818b52967
-- title:
--   Bdy: mem range of cls
-- statement:
--   The Bdy construction uses the mem range of cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemRangeOfCls.lean#L265-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemRangeOfCls.lean#L265-L268

import Mathlib
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_b4.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BetaAtAddLeftAndDiagEqTwoOrder
import Definitions.hex_13.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGoodIntegral
import Definitions.hex_60.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRangeOfCls
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Bdy
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R]
variable (Dg : DegData R (maximalIdeal R))
variable {Dg}
omit [IsLocalRing R]

theorem GlobalTheory.LocM.Bdy.mem_range_of_cls {x : (FractionRing R)ˣ} {r : R} (hr : r ≠ 0) (h : (x : Cls R) = toK r hr) :
    (x : FractionRing R) ∈ (algebraMap R (FractionRing R)).range := by sorry
