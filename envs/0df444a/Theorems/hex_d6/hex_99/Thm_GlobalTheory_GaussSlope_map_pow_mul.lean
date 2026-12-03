-- Prove2me | Theorems.hex_d6.hex_99.Thm_GlobalTheory_GaussSlope_map_pow_mul
-- name    : GlobalTheory.GaussSlope.map_pow_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T06:46:11.685023+00:00
-- url     : https://prove2.me/theorems/d6994805-25b1-5afa-95ad-58dfc83459dd
-- title:
--   Gauss Slope: map pow mul
-- statement:
--   The Gauss Slope construction uses the map pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AcrisGaussNormEventuallyMonomial.lean#L67-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AcrisGaussNormEventuallyMonomial.lean#L67-L71

import Mathlib
import Definitions.hex_4e.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsCrisP
import Definitions.hex_4f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Acris0TorsionFree
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_eb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AcrisGaussNormEventuallyMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.MemLoc
open scoped Formalism.Per
open Filter Topology
open GlobalTheory GlobalTheory.GaussSlope

theorem GlobalTheory.GaussSlope.map_pow_mul {R : Type} [CommRing R] (N : R → ℝ) (hmul : ∀ x y, N (x * y) = N x * N y)
    (p x : R) (k : ℕ) : N (p ^ k * x) = N p ^ k * N x := by sorry
