-- Prove2me | Theorems.hex_5d.hex_78.Thm_GroundTheory_Automorphic_Spherical_iwasawaUnip_mem
-- name    : GroundTheory.Automorphic.Spherical.iwasawaUnip_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T15:47:17.701745+00:00
-- url     : https://prove2.me/theorems/5d78d582-62bf-52f5-8abe-94756b5eaf39
-- title:
--   Spherical: iwasawa Unip mem
-- statement:
--   The Spherical construction uses the iwasawa Unip mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldWhittaker.lean#L100-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldWhittaker.lean#L100-L101

import Mathlib
import Definitions.hex_7f.hex_1d.Def_GroundTheory_AutomorphicForms_MacdonaldFormula
import Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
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
open GroundTheory.Automorphic.Spherical
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra Finset
open scoped ValuativeRel
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
attribute [local instance] GroundTheory.Automorphic.Spherical.fintypeResidue''

theorem GroundTheory.Automorphic.Spherical.iwasawaUnip_mem (g : GL (Fin n) F) : iwasawaUnip g ∈ unipotent F n := by sorry
