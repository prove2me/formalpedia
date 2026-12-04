-- Prove2me | Theorems.hex_a9.hex_b9.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archExp_add
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.archExp_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:02:15.261419+00:00
-- url     : https://prove2.me/theorems/a9b99c2c-cf18-5571-9f12-c6fa3ed1dee3
-- title:
--   Cuspidal Spectrum: arch Exp add
-- statement:
--   The Cuspidal Spectrum construction uses the arch Exp add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/CuspFormsDiff.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/CuspFormsDiff.lean#L53-L56

import Mathlib
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_25.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_AltSum
import Definitions.hex_b2.hex_18.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDiff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set MeasureTheory
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.archExp_add {Y Z : ArchMatrix K n} (h : Commute Y Z) :
    archExp (Y + Z) = archExp Y * archExp Z := by sorry
