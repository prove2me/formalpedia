-- Prove2me | Theorems.hex_6c.hex_78.Thm_GroundTheory_Automorphic_Spherical_continuous_of_mul_right_invariant
-- name    : GroundTheory.Automorphic.Spherical.continuous_of_mul_right_invariant
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:32:51.244159+00:00
-- url     : https://prove2.me/theorems/6c78d812-c810-5d80-a4d9-29773824091e
-- title:
--   Spherical: continuous of mul right invariant
-- statement:
--   The Spherical construction uses the continuous of mul right invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldHecke.lean#L263-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldHecke.lean#L263-L269

import Mathlib
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Definitions.hex_1d.hex_7b.Def_GroundTheory_AutomorphicForms_WhittakerGroups
import Definitions.hex_14.hex_6f.Def_GroundTheory_AutomorphicForms_AffineBruhat
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_a6.hex_f9.Def_GroundTheory_AutomorphicForms_MacdonaldHecke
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
open scoped ValuativeRel Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
attribute [local instance] GroundTheory.Automorphic.Spherical.fintypeResidue
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
omit [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]

theorem GroundTheory.Automorphic.Spherical.continuous_of_mul_right_invariant {f : GL (Fin n) F → ℂ}
    (hf : ∀ g, ∀ k ∈ integralGL F n, f (g * k) = f g) : Continuous f := by sorry
