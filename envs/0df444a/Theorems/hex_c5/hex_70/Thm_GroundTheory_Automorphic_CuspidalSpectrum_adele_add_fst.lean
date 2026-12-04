-- Prove2me | Theorems.hex_c5.hex_70.Thm_GroundTheory_Automorphic_CuspidalSpectrum_adele_add_fst
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.adele_add_fst
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:43:41.430363+00:00
-- url     : https://prove2.me/theorems/c5709c6e-51cf-59ff-a9a3-e9965c7171f3
-- title:
--   Cuspidal Spectrum: adele add fst
-- statement:
--   The Cuspidal Spectrum construction uses the adele add fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelFinite.lean#L85-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelFinite.lean#L85-L85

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.adele_add_fst (p q : 𝔸[K]) : (p + q).1 = p.1 + q.1 := by sorry
