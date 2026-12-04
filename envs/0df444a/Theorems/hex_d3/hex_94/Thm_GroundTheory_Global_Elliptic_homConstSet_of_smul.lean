-- Prove2me | Theorems.hex_d3.hex_94.Thm_GroundTheory_Global_Elliptic_homConstSet_of_smul
-- name    : GroundTheory.Global.Elliptic.homConstSet_of_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:44:06.127728+00:00
-- url     : https://prove2.me/theorems/d3942898-d81f-5d3f-bd22-56fad780272d
-- title:
--   Elliptic: hom Const Set of smul
-- statement:
--   The Elliptic construction uses the hom Const Set of smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AlgebraicityClass.lean#L101-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ComplexMultiplication/AlgebraicityClass.lean#L101-L115

import Mathlib
import Definitions.hex_28.hex_ee.Def_GroundTheory_GlobalFields_ComplexMultiplication_Algebraicity
import Definitions.hex_38.hex_f3.Def_GroundTheory_GlobalFields_ComplexMultiplication_AlgebraicityClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module WeierstrassCurve GroundTheory.Arith.Abelian
open scoped nonZeroDivisors
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable {K : Type*} [Field K] [NumberField K] (σ₀ : K →+* ℂ)
variable (hK : finrank ℚ K = 2) [IsTotallyComplex K]
include hK

theorem GroundTheory.Global.Elliptic.homConstSet_of_smul {E E' : CMCurve K} {𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ}
    (h : (ellMulAction σ₀ hK).smul (ClassGroup.mk K 𝔞) E.toEll = E'.toEll) :
    ∃ c : ℂ, c ≠ 0 ∧
      (homConstSet E.curve E'.curve : Set ℂ) = (c * ·) '' idealLattice σ₀ ↑𝔞⁻¹ := by sorry
