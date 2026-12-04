-- Prove2me | Theorems.hex_62.hex_82.Thm_GlobalTheory_TwistCube_powMap_comp
-- name    : GlobalTheory.TwistCube.powMap_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:41:18.371821+00:00
-- url     : https://prove2.me/theorems/6282e1c2-72fd-59ab-99f0-1021573d6547
-- title:
--   Twist Cube: pow Map comp
-- statement:
--   The Twist Cube construction uses the pow Map comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechTwistNonzeroLocusMaps.lean#L31-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CechTwistNonzeroLocusMaps.lean#L31-L35

import Mathlib
import Definitions.hex_3c.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsPowMulPowEqOfIsZeroCechH
import Definitions.hex_d4.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_EventuallyExistsResMEqMulSecOfEqZpowSec
import Definitions.hex_4f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechTwistNonzeroLocusMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory
set_option autoImplicit false
noncomputable section
open GlobalTheory
open GlobalTheory.TwistCube
open Twist
variable {X : Scheme.{0}} (F : X.Modules) {L : LB X}

theorem GlobalTheory.TwistCube.powMap_comp (hL : L.IsLB) (σ : LB.Sec (lbZPow L 1)) (j c d : ℕ) (h : c + j = d)
    (h' : (c : ℤ) + (j : ℤ) * 1 = d) :
    powMap F hL σ c ≫ mulSecOfEq F (zpowSec σ j) h' = powMap F hL σ d := by sorry
