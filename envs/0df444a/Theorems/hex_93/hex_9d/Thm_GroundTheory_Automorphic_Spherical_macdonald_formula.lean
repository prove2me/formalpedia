-- Prove2me | Theorems.hex_93.hex_9d.Thm_GroundTheory_Automorphic_Spherical_macdonald_formula
-- name    : GroundTheory.Automorphic.Spherical.macdonald_formula
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:34:50.749851+00:00
-- url     : https://prove2.me/theorems/939dfcf6-2596-5ef9-bd21-dd2b093d8330
-- title:
--   Spherical: macdonald formula
-- statement:
--   The Spherical construction uses the macdonald formula property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldFormula.lean#L149-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldFormula.lean#L149-L161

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
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.Spherical.macdonald_formula (z : Fin n → ℂˣ) {l : Fin n → ℤ} (hl : Antitone l) :
    zonalSpherical μ z (torusPow F n l) =
      halfModulus F l * (vWeight ((qF F : ℂ))⁻¹ l / vPoly n ((qF F : ℂ))⁻¹) *
        evalAt z (hallLittlewoodP ((qF F : ℂ))⁻¹ l) := by sorry
