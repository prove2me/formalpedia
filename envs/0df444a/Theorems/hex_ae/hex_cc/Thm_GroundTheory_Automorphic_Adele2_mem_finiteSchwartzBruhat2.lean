-- Prove2me | Theorems.hex_ae.hex_cc.Thm_GroundTheory_Automorphic_Adele2_mem_finiteSchwartzBruhat2
-- name    : GroundTheory.Automorphic.Adele2.mem_finiteSchwartzBruhat2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:02:34.371418+00:00
-- url     : https://prove2.me/theorems/aecc79ec-c576-43ed-b0a5-7f46691bba2b
-- title:
--   Adele2: mem finite Schwartz Bruhat2
-- statement:
--   The Adele2 construction uses the mem finite Schwartz Bruhat2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/ExistsForallAddEqOfMemFiniteSchwartzBruhat2.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/ExistsForallAddEqOfMemFiniteSchwartzBruhat2.lean#L20-L22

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

theorem GroundTheory.Automorphic.Adele2.mem_finiteSchwartzBruhat2 {f : (Fin 2 → 𝔸ᶠ[K]) → ℂ} :
    f ∈ finiteSchwartzBruhat2 K ↔ IsLocallyConstant f ∧ HasCompactSupport f := by sorry
