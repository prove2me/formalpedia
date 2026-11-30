-- Prove2me | Theorems.hex_70.hex_e7.Thm_GroundTheory_Automorphic_Spherical_mul_tailSum_le
-- name    : GroundTheory.Automorphic.Spherical.mul_tailSum_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:26:21.296165+00:00
-- url     : https://prove2.me/theorems/70e7ae63-64fe-5c01-9ec9-291eaf60f4a3
-- title:
--   Spherical: mul tail Sum le
-- statement:
--   The Spherical construction uses the mul tail Sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeTriangular.lean#L53-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeTriangular.lean#L53-L76

import Mathlib
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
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
open MeasureTheory GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}

theorem GroundTheory.Automorphic.Spherical.mul_tailSum_le {ν : Fin n → ℤ} (hν : Antitone ν) {m : ℕ} (hm : m ≤ n) :
    (n : ℤ) * tailSum ν hm ≤ m * ∑ i, ν i := by sorry
