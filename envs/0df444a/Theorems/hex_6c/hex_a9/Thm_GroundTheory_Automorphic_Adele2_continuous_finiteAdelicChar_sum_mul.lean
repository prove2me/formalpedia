-- Prove2me | Theorems.hex_6c.hex_a9.Thm_GroundTheory_Automorphic_Adele2_continuous_finiteAdelicChar_sum_mul
-- name    : GroundTheory.Automorphic.Adele2.continuous_finiteAdelicChar_sum_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:42:59.503535+00:00
-- url     : https://prove2.me/theorems/6ca98767-01e4-567c-8ee5-55808b352145
-- title:
--   Adele2: continuous finite Adelic Char sum mul
-- statement:
--   The Adele2 construction uses the continuous finite Adelic Char sum mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/ExistsForallAddEqOfMemFiniteSchwartzBruhat2.lean#L192-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/ExistsForallAddEqOfMemFiniteSchwartzBruhat2.lean#L192-L195

import Mathlib
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_36.hex_e7.Def_GroundTheory_AutomorphicForms_GL2_ExistsForallAddEqOfMemFiniteSchwartzBruhat2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Adele2
open GroundTheory.Global NumberField IsDedekindDomain MeasureTheory Measure Filter Topology
open scoped NumberField.AdeleRing Matrix nonZeroDivisors Pointwise
noncomputable section
variable (K : Type*) [Field K] [NumberField K]
variable {K}

theorem GroundTheory.Automorphic.Adele2.continuous_finiteAdelicChar_sum_mul (y : Fin 2 → 𝔸ᶠ[K]) :
    Continuous fun x : Fin 2 → 𝔸ᶠ[K] ↦ (finiteAdelicChar K (∑ i, x i * y i) : ℂ) := by sorry
