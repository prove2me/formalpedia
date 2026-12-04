-- Prove2me | Theorems.hex_71.hex_f4.Thm_GroundTheory_Automorphic_CuspidalSpectrum_prodEquiv_unipGL_fst
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.prodEquiv_unipGL_fst
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:18:37.719182+00:00
-- url     : https://prove2.me/theorems/71f4c860-6bf1-520b-9779-34d87b190711
-- title:
--   Cuspidal Spectrum: prod Equiv unip GL fst
-- statement:
--   The Cuspidal Spectrum construction uses the prod Equiv unip GL fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelFinite.lean#L97-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelFinite.lean#L97-L107

import Mathlib
import Definitions.hex_04.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SmoothingFinite
import Definitions.hex_51.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Topology
open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.prodEquiv_unipGL_fst {r : ℕ} (z : UPos n r → 𝔸[K]) (hz : ∀ p, (z p).1 = 0) :
    (AdelicGLn.prodEquiv K n (unipGL z)).1 = 1 := by sorry
