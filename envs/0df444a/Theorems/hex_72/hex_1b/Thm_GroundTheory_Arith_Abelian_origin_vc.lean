-- Prove2me | Theorems.hex_72.hex_1b.Thm_GroundTheory_Arith_Abelian_origin_vc
-- name    : GroundTheory.Arith.Abelian.origin_vc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T12:24:23.381277+00:00
-- url     : https://prove2.me/theorems/721be743-1962-5935-ab09-0aff12cd850a
-- title:
--   Abelian: origin vc
-- statement:
--   The Abelian construction uses the origin vc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronLine.lean#L227-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronLine.lean#L227-L239

import Mathlib
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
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
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
open IsLocalRing
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
local notation "ι" => algebraMap 𝒪 K
variable {π : 𝒪} (hπ : Irreducible π)
include hπ

theorem GroundTheory.Arith.Abelian.origin_vc {x₀ y₀ : 𝒪} (h : W.toAffine.Equation x₀ y₀)
    (hs : ¬(curveRed W).Nonsingular (residue 𝒪 x₀) (residue 𝒪 y₀)) :
    (((⟨1, x₀, 0, y₀⟩ : VariableChange 𝒪) • W).a₆ = 0 ∧
      π ∣ ((⟨1, x₀, 0, y₀⟩ : VariableChange 𝒪) • W).a₃ ∧
      π ∣ ((⟨1, x₀, 0, y₀⟩ : VariableChange 𝒪) • W).a₄) := by sorry
