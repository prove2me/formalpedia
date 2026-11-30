-- Prove2me | Theorems.hex_be.hex_8d.Thm_GroundTheory_Automorphic_GLnLocal_iUnion_doubleCoset_affineWeylGL
-- name    : GroundTheory.Automorphic.GLnLocal.iUnion_doubleCoset_affineWeylGL
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:00:23.976459+00:00
-- url     : https://prove2.me/theorems/be8de1c1-b875-5fe5-998d-5892b00b8bfb
-- title:
--   GLn Local: i Union double Coset affine Weyl GL
-- statement:
--   The GLn Local construction uses the i Union double Coset affine Weyl GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AffineBruhat.lean#L614-L618
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AffineBruhat.lean#L614-L618

import Mathlib
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_d0.hex_7d.Def_GroundTheory_AutomorphicForms_GLnLattice
import Definitions.hex_c4.hex_a7.Def_GroundTheory_AutomorphicForms_FiniteBruhat
import Definitions.hex_14.hex_6f.Def_GroundTheory_AutomorphicForms_AffineBruhat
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
open Matrix DoubleCoset ValuativeRel
open GroundTheory.Automorphic.GLnLocal
variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  (n : ℕ)
local notation "ϖ" => ((uniformizer F : 𝒪[F]) : F)

theorem GroundTheory.Automorphic.GLnLocal.iUnion_doubleCoset_affineWeylGL :
    ⋃ w : ExtendedAffineWeyl n, doubleCoset (affineWeylGL F n w) (iwahori F n) (iwahori F n) =
      Set.univ := by sorry
