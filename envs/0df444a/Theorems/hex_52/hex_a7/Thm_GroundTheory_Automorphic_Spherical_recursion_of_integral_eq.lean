-- Prove2me | Theorems.hex_52.hex_a7.Thm_GroundTheory_Automorphic_Spherical_recursion_of_integral_eq
-- name    : GroundTheory.Automorphic.Spherical.recursion_of_integral_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-30T15:33:51.598031+00:00
-- url     : https://prove2.me/theorems/52a76257-e55e-5bb0-a98a-b2b143b7db8b
-- title:
--   Spherical: recursion of integral eq
-- statement:
--   The Spherical construction uses the recursion of integral eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldSpherical.lean#L190-L206
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/MacdonaldSpherical.lean#L190-L206

import Mathlib
import Definitions.hex_a6.hex_f9.Def_GroundTheory_AutomorphicForms_MacdonaldHecke
import Definitions.hex_11.hex_bb.Def_GroundTheory_AutomorphicForms_MacdonaldSpherical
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
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra Parabolic AddMonoidAlgebra Finset
open scoped ValuativeRel Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
attribute [local instance] GroundTheory.Automorphic.Spherical.fintypeResidue'
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.Spherical.recursion_of_integral_eq (z : Fin n → ℂˣ) {f : GL (Fin n) F → ℂ}
    (hfK : ∀ g, ∀ k ∈ integralGL F n, f (g * k) = f g)
    (hfN : ∀ u ∈ unipotent F n ⊓ integralGL F n, ∀ g, f (u * g) = f g)
    {l : Fin n → ℤ} (hl : Antitone l) {r : ℕ} (hr : r ≤ n)
    (heig : ∫ x, (minusculeHecke μ r : HeckeAlgebra μ) x * f (torusPow F n l * x) ∂μ =
      evalAt z (satakeTransform μ (minusculeHecke μ r)) * f (torusPow F n l)) :
    sqrtQ F ^ (r * (n - r)) * evalAt z (esymmL n r) * f (torusPow F n l) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
        (kappa F S : ℂ) * f (torusPow F n (l + lamS S)) := by sorry
