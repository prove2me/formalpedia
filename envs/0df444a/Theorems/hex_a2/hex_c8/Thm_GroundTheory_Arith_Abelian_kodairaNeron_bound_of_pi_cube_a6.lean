-- Prove2me | Theorems.hex_a2.hex_c8.Thm_GroundTheory_Arith_Abelian_kodairaNeron_bound_of_pi_cube_a6
-- name    : GroundTheory.Arith.Abelian.kodairaNeron_bound_of_pi_cube_a6
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T12:53:54.475739+00:00
-- url     : https://prove2.me/theorems/a2c86edd-50bd-5b85-b74e-fbbef5a9983b
-- title:
--   Abelian: kodaira Neron bound of pi cube a6
-- statement:
--   The Abelian construction uses the kodaira Neron bound of pi cube a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronAdditive.lean#L37-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronAdditive.lean#L37-L60

import Mathlib
import Definitions.hex_e1.hex_88.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronIstar
import Definitions.hex_ac.hex_d7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronAdditive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [DecidableEq K]
  [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
  (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic] {π : 𝒪} (hπ : Irreducible π)
include hπ

theorem GroundTheory.Arith.Abelian.kodairaNeron_bound_of_pi_cube_a6 (hΔ : W.Δ ≠ 0) (hmin : ∀ C : VariableChange 𝒪, ¬Scalable π (C • W))
    {A₁ A₂ A₃ A₄ A₆ : 𝒪} (h1 : W.a₁ = π * A₁) (h2 : W.a₂ = π * A₂)
    (h3 : W.a₃ = π ^ 2 * A₃) (h4 : W.a₄ = π ^ 2 * A₄) (h6 : W.a₆ = π ^ 3 * A₆) :
    KNBound K W 4 := by sorry
