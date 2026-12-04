-- Prove2me | Theorems.hex_af.hex_13.Thm_GroundTheory_Automorphic_CuspidalSpectrum_adele_one_snd
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.adele_one_snd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:17:39.673044+00:00
-- url     : https://prove2.me/theorems/af132197-52d8-57cf-b0e6-5f1c71b438bc
-- title:
--   Cuspidal Spectrum: adele one snd
-- statement:
--   The Cuspidal Spectrum construction uses the adele one snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelFinite.lean#L91-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelFinite.lean#L91-L91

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.adele_one_snd : (1 : 𝔸[K]).2 = 1 := by sorry
