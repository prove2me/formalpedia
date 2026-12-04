-- Prove2me | Theorems.hex_96.hex_7c.Thm_P2M_GroundTheory_Automorphic_CuspidalSpectrum_continuous_unipMatrix__04443b48d5a7
-- name    : P2M_GroundTheory_Automorphic_CuspidalSpectrum_continuous_unipMatrix__04443b48d5a7
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:02:09.370364+00:00
-- url     : https://prove2.me/theorems/967c4c3d-cf42-5a17-867c-a32987e0a290
-- title:
--   P2 M Ground Theory Automorphic Cuspidal Spectrum continuous unip Matrix  04443b48d5a7: P2 M Ground Theory Automorphic Cuspidal Spectrum continuous unip Matrix  04443b48d5a7
-- statement:
--   The P2 M Ground Theory Automorphic Cuspidal Spectrum continuous unip Matrix  04443b48d5a7 construction uses the P2 M Ground Theory Automorphic Cuspidal Spectrum continuous unip Matrix  04443b48d5a7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelFinite.lean#L72-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelFinite.lean#L72-L79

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

theorem P2M_GroundTheory_Automorphic_CuspidalSpectrum_continuous_unipMatrix__04443b48d5a7 {r : ℕ} {R : Type*} [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] :
    Continuous (unipMatrix : (UPos n r → R) → Matrix (Fin n) (Fin n) R) := by sorry

alias «GroundTheory».«Automorphic».«CuspidalSpectrum».«continuous_unipMatrix'» := P2M_GroundTheory_Automorphic_CuspidalSpectrum_continuous_unipMatrix__04443b48d5a7
