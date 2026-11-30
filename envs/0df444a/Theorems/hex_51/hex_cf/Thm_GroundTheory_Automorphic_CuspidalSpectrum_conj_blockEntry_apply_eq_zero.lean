-- Prove2me | Theorems.hex_51.hex_cf.Thm_GroundTheory_Automorphic_CuspidalSpectrum_conj_blockEntry_apply_eq_zero
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.conj_blockEntry_apply_eq_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T22:01:05.836164+00:00
-- url     : https://prove2.me/theorems/51cf6aad-5366-569c-adb9-fc7806aa08be
-- title:
--   Cuspidal Spectrum: conj block Entry apply eq zero
-- statement:
--   The Cuspidal Spectrum construction uses the conj block Entry apply eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelConj.lean#L90-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelConj.lean#L90-L110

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.conj_blockEntry_apply_eq_zero {r : ℕ} {b : AdelicGLn.AdelicGL K n} (hb : b ∈ adelicBorel)
    (P : UPos n r → 𝔸[K]) {i j : Fin n} (hij : ¬ ((i : ℕ) < r ∧ r ≤ (j : ℕ))) :
    (((b⁻¹ : AdelicGLn.AdelicGL K n) : Matrix (Fin n) (Fin n) 𝔸[K]) * blockEntry P *
      (b : Matrix (Fin n) (Fin n) 𝔸[K])) i j = 0 := by sorry
