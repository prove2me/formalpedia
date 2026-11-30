-- Prove2me | Theorems.hex_bd.hex_fe.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archMat_apply
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.archMat_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:00:51.260243+00:00
-- url     : https://prove2.me/theorems/bdfef3e6-6e88-58f0-8e11-5cd304801b42
-- title:
--   Cuspidal Spectrum: arch Mat apply
-- statement:
--   The Cuspidal Spectrum construction uses the arch Mat apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelConj.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelConj.lean#L72-L74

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.archMat_apply (M : Matrix (Fin n) (Fin n) 𝔸[K]) (i j : Fin n) :
    (archMat K n M : Matrix (Fin n) (Fin n) (mixedEmbedding.mixedSpace K)) i j =
      InfiniteAdeleRing.ringEquiv_mixedSpace K ((M i j).1) := by sorry
