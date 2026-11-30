-- Prove2me | Theorems.hex_50.hex_5c.Thm_GroundTheory_Automorphic_Adele2_finiteFourier2_zero
-- name    : GroundTheory.Automorphic.Adele2.finiteFourier2_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:50:06.41706+00:00
-- url     : https://prove2.me/theorems/505c4c5c-608e-5e46-a34b-a3f8d1656806
-- title:
--   Adele2: finite Fourier2 zero
-- statement:
--   The Adele2 construction uses the finite Fourier2 zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/ExistsForallAddEqOfMemFiniteSchwartzBruhat2.lean#L217-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/ExistsForallAddEqOfMemFiniteSchwartzBruhat2.lean#L217-L219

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

theorem GroundTheory.Automorphic.Adele2.finiteFourier2_zero : finiteFourier2 K (0 : (Fin 2 → 𝔸ᶠ[K]) → ℂ) = 0 := by sorry
