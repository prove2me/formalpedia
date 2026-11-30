-- Prove2me | Theorems.hex_89.hex_29.Thm_GroundTheory_Automorphic_Spherical_tailSum_self
-- name    : GroundTheory.Automorphic.Spherical.tailSum_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T15:26:12.240758+00:00
-- url     : https://prove2.me/theorems/89294821-dd83-5e1e-9fc6-0bb06b273621
-- title:
--   Spherical: tail Sum self
-- statement:
--   The Spherical construction uses the tail Sum self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeTriangular.lean#L15-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/SatakeTriangular.lean#L15-L18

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

theorem GroundTheory.Automorphic.Spherical.tailSum_self (l : Fin n → ℤ) : tailSum l (le_refl n) = ∑ i, l i := by sorry
