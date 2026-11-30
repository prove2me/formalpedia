-- Prove2me | Theorems.hex_d2.hex_72.Thm_GroundTheory_Automorphic_CuspidalSpectrum_diagonal_mul_mul_diagonal_apply
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.diagonal_mul_mul_diagonal_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:01:18.422404+00:00
-- url     : https://prove2.me/theorems/d272c55d-d284-50bb-a00c-241c2829709c
-- title:
--   Cuspidal Spectrum: diagonal mul mul diagonal apply
-- statement:
--   The Cuspidal Spectrum construction uses the diagonal mul mul diagonal apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelConj.lean#L169-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelConj.lean#L169-L172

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.diagonal_mul_mul_diagonal_apply {R : Type*} [CommRing R] (e d : Fin n → R)
    (Z : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    (Matrix.diagonal e * Z * Matrix.diagonal d) i j = e i * Z i j * d j := by sorry
