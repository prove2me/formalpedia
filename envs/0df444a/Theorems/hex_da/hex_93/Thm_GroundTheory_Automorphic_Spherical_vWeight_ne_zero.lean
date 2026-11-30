-- Prove2me | Theorems.hex_da.hex_93.Thm_GroundTheory_Automorphic_Spherical_vWeight_ne_zero
-- name    : GroundTheory.Automorphic.Spherical.vWeight_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:34:53.62183+00:00
-- url     : https://prove2.me/theorems/da9346fb-96da-58df-afff-09300696fc83
-- title:
--   Spherical: v Weight ne zero
-- statement:
--   The Spherical construction uses the v Weight ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldFormula.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldFormula.lean#L34-L36

import Mathlib
import Definitions.hex_11.hex_bb.Def_GroundTheory_AutomorphicForms_MacdonaldSpherical
import Definitions.hex_72.hex_51.Def_GroundTheory_AutomorphicForms_MacdonaldNormalization
import Definitions.hex_7f.hex_1d.Def_GroundTheory_AutomorphicForms_MacdonaldFormula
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

theorem GroundTheory.Automorphic.Spherical.vWeight_ne_zero {t : ℂ} (ht : Function.Injective fun k : ℕ => t ^ k) (l : Fin n → ℤ) :
    vWeight t l ≠ 0 := by sorry
