-- Prove2me | Theorems.hex_d3.hex_a8.Thm_GroundTheory_Automorphic_Spherical_det_mem_of_forall_mem
-- name    : GroundTheory.Automorphic.Spherical.det_mem_of_forall_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T12:29:16.2548+00:00
-- url     : https://prove2.me/theorems/d3a81e39-1f4f-4b42-a5c2-600de8d8890c
-- title:
--   Spherical: det mem of forall mem
-- statement:
--   The Spherical construction uses the det mem of forall mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SphericalTriangular.lean#L73-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SphericalTriangular.lean#L73-L82

import Mathlib
import Definitions.hex_fb.hex_5c.Def_GroundTheory_AutomorphicForms_SphericalSatake
import Definitions.hex_36.hex_76.Def_GroundTheory_AutomorphicForms_SphericalTriangular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra ValuativeRel
open scoped ValuativeRel
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}

theorem GroundTheory.Automorphic.Spherical.det_mem_of_forall_mem {m : ℕ} {M : Matrix (Fin m) (Fin m) F} (hM : ∀ i j, M i j ∈ 𝒪[F]) :
    M.det ∈ 𝒪[F] := by sorry
