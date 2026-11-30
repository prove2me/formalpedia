-- Prove2me | Theorems.hex_5b.hex_1a.Thm_GroundTheory_Automorphic_GJMatrix_mem_finiteSchwartzBruhatPi
-- name    : GroundTheory.Automorphic.GJMatrix.mem_finiteSchwartzBruhatPi
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T11:02:19.382746+00:00
-- url     : https://prove2.me/theorems/5b1a9832-94c6-5981-ba44-657a5ec5c05c
-- title:
--   GJMatrix: mem finite Schwartz Bruhat Pi
-- statement:
--   The GJMatrix construction uses the mem finite Schwartz Bruhat Pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixFinite.lean#L148-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixFinite.lean#L148-L150

import Mathlib
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open GroundTheory.Global NumberField IsDedekindDomain MeasureTheory Measure Filter Topology
open scoped NumberField.AdeleRing nonZeroDivisors Pointwise
noncomputable section
variable (K : Type*) [Field K] [NumberField K] {ι : Type*} [Fintype ι]
omit [Fintype ι]

theorem GroundTheory.Automorphic.GJMatrix.mem_finiteSchwartzBruhatPi {f : (ι → 𝔸ᶠ[K]) → ℂ} :
    f ∈ finiteSchwartzBruhatPi K ↔ IsLocallyConstant f ∧ HasCompactSupport f := by sorry
