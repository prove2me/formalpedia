-- Prove2me | Theorems.hex_6f.hex_1f.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archMat_diagonal
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.archMat_diagonal
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:01:17.05833+00:00
-- url     : https://prove2.me/theorems/6f1f9ed5-bfde-57b5-ab81-467cd443d017
-- title:
--   Cuspidal Spectrum: arch Mat diagonal
-- statement:
--   The Cuspidal Spectrum construction uses the arch Mat diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelConj.lean#L81-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelConj.lean#L81-L88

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.archMat_diagonal (d : Fin n → 𝔸[K]) :
    (archMat K n (Matrix.diagonal d) : Matrix (Fin n) (Fin n) (mixedEmbedding.mixedSpace K)) =
      Matrix.diagonal fun i => InfiniteAdeleRing.ringEquiv_mixedSpace K (d i).1 := by sorry
