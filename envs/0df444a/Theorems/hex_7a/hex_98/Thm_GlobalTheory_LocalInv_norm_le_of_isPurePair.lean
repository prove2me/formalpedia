-- Prove2me | Theorems.hex_7a.hex_98.Thm_GlobalTheory_LocalInv_norm_le_of_isPurePair
-- name    : GlobalTheory.LocalInv.norm_le_of_isPurePair
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:34:27.391476+00:00
-- url     : https://prove2.me/theorems/7a980ed8-f351-5828-9d85-49b14e69e160
-- title:
--   Local Inv: norm le of is Pure Pair
-- statement:
--   The Local Inv construction uses the norm le of is Pure Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PowFinrankEqZeroOfIsNilpotent.lean#L20-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/PowFinrankEqZeroOfIsNilpotent.lean#L20-L64

import Mathlib
import Definitions.hex_18.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RankOneUnitary
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_62.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PowFinrankEqZeroOfIsNilpotent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module Polynomial
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open GlobalTheory.WeilDeligne
open GlobalTheory GlobalTheory.LocalInv

theorem GlobalTheory.LocalInv.norm_le_of_isPurePair {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {q : ℝ} (hq : 1 < q) {f N : End ℂ V} (hN : IsNilpotent N) (hp : IsPurePair q f N) {α : ℂ}
    (hα : f.HasEigenvalue α) :
    q ^ (-(((finrank ℂ V : ℝ) - 1) / 2)) ≤ ‖α‖ ∧ ‖α‖ ≤ q ^ (((finrank ℂ V : ℝ) - 1) / 2) := by sorry
