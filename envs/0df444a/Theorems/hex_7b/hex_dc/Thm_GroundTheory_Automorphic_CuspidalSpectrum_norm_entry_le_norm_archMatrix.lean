-- Prove2me | Theorems.hex_7b.hex_dc.Thm_GroundTheory_Automorphic_CuspidalSpectrum_norm_entry_le_norm_archMatrix
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.norm_entry_le_norm_archMatrix
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:01:17.775234+00:00
-- url     : https://prove2.me/theorems/7bdcad25-b14c-532d-8b05-999a574dfa98
-- title:
--   Cuspidal Spectrum: norm entry le norm arch Matrix
-- statement:
--   The Cuspidal Spectrum construction uses the norm entry le norm arch Matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelConj.lean#L55-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelConj.lean#L55-L64

import Mathlib
import Definitions.hex_89.hex_f9.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Set Filter Topology Matrix
open scoped NumberField.AdeleRing Classical
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.norm_entry_le_norm_archMatrix (M : ArchMatrix K n) (i j : Fin n) :
    ‖(M : Matrix (Fin n) (Fin n) (mixedEmbedding.mixedSpace K)) i j‖ ≤ ‖M‖ := by sorry
