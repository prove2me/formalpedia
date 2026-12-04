-- Prove2me | Theorems.hex_c8.hex_b1.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_abs_archBasis_repr_le
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.exists_abs_archBasis_repr_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:01:58.731165+00:00
-- url     : https://prove2.me/theorems/c8b16770-d772-56d1-9f1c-88eafa6b54b2
-- title:
--   Cuspidal Spectrum: exists abs arch Basis repr le
-- statement:
--   The Cuspidal Spectrum construction uses the exists abs arch Basis repr le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/CuspFormsDiff.lean#L185-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/CuspFormsDiff.lean#L185-L191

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.exists_abs_archBasis_repr_le :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ (Y : ArchMatrix K n) (j : Fin (archDim K n)),
      |(archBasis K n).repr Y j| ≤ c * ‖Y‖ := by sorry
