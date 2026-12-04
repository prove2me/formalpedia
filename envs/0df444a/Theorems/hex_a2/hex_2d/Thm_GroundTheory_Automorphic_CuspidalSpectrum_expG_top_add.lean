-- Prove2me | Theorems.hex_a2.hex_2d.Thm_GroundTheory_Automorphic_CuspidalSpectrum_expG_top_add
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.expG_top_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:53:36.158606+00:00
-- url     : https://prove2.me/theorems/a22dd81d-eedf-59ab-bf84-f7b368220425
-- title:
--   Cuspidal Spectrum: exp G top add
-- statement:
--   The Cuspidal Spectrum construction uses the exp G top add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/CuspFormsDiff.lean#L41-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/CuspFormsDiff.lean#L41-L47

import Mathlib
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_25.hex_2a.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_AltSum
import Definitions.hex_b2.hex_18.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsDiff
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.expG_top_add {Y Z : ArchMatrix K n} (h : Commute Y Z) :
    (isExpLieAlgebra K n).expG ⟨Y + Z, Submodule.mem_top⟩ =
      (isExpLieAlgebra K n).expG ⟨Y, Submodule.mem_top⟩ *
        (isExpLieAlgebra K n).expG ⟨Z, Submodule.mem_top⟩ := by sorry
