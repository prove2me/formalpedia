-- Prove2me | Theorems.hex_9b.hex_75.Thm_GroundTheory_Automorphic_Adele2_isCompact_idealFiniteAdeles2
-- name    : GroundTheory.Automorphic.Adele2.isCompact_idealFiniteAdeles2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:41:06.634569+00:00
-- url     : https://prove2.me/theorems/9b751451-72c5-5756-94fa-3c21df892095
-- title:
--   Adele2: is Compact ideal Finite Adeles2
-- statement:
--   The Adele2 construction uses the is Compact ideal Finite Adeles2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/ExistsForallAddEqOfMemFiniteSchwartzBruhat2.lean#L73-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/ExistsForallAddEqOfMemFiniteSchwartzBruhat2.lean#L73-L76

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

theorem GroundTheory.Automorphic.Adele2.isCompact_idealFiniteAdeles2 (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    IsCompact (idealFiniteAdeles2 I : Set (Fin 2 → 𝔸ᶠ[K])) := by sorry
