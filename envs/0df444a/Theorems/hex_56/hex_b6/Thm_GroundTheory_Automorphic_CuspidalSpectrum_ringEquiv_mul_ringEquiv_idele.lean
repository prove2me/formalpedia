-- Prove2me | Theorems.hex_56.hex_b6.Thm_GroundTheory_Automorphic_CuspidalSpectrum_ringEquiv_mul_ringEquiv_idele
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.ringEquiv_mul_ringEquiv_idele
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T22:04:31.920884+00:00
-- url     : https://prove2.me/theorems/56b6d074-6edc-4009-a740-8bd879ef691d
-- title:
--   Cuspidal Spectrum: ring Equiv mul ring Equiv idele
-- statement:
--   The Cuspidal Spectrum construction uses the ring Equiv mul ring Equiv idele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelConj.lean#L182-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelConj.lean#L182-L187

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.ringEquiv_mul_ringEquiv_idele (u v : GroundTheory.Global.IdeleGroup K) :
    InfiniteAdeleRing.ringEquiv_mixedSpace K ((u : 𝔸[K]).1) *
        InfiniteAdeleRing.ringEquiv_mixedSpace K ((v : 𝔸[K]).1) =
      InfiniteAdeleRing.ringEquiv_mixedSpace K (((u * v : GroundTheory.Global.IdeleGroup K) : 𝔸[K]).1) := by sorry
