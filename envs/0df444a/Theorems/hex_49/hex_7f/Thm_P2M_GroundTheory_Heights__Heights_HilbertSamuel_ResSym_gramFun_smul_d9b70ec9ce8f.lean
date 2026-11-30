-- Prove2me | Theorems.hex_49.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_gramFun_smul_d9b70ec9ce8f
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_gramFun_smul_d9b70ec9ce8f
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:14:58.652439+00:00
-- url     : https://prove2.me/theorems/497f3843-f796-5911-b2f4-504eec5fbacc
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym gram Fun smul d9b70ec9ce8f: P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym gram Fun smul d9b70ec9ce8f
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym gram Fun smul d9b70ec9ce8f construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Res Sym gram Fun smul d9b70ec9ce8f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymGram.lean#L20-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/ResSymGram.lean#L20-L34

import Mathlib
import Definitions.hex_af.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymMeasure
import Definitions.hex_a2.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionSup
import Definitions.hex_44.hex_1d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CSandwichStB
import Definitions.hex_f4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResSym
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.AnForm.M
open scoped ENNReal ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_gramFun_smul_d9b70ec9ce8f {m : ConeMetric ℂ (Ix κ)} {n : ℕ} {b b' : MvPolynomial (Ix κ) ℚ}
    (hb : ∃ f : MvPolynomial (Ix κ) ℤ, f.IsHomogeneous n ∧ b = map (Int.castRingHom ℚ) f)
    (hb' : ∃ f : MvPolynomial (Ix κ) ℤ, f.IsHomogeneous n ∧ b' = map (Int.castRingHom ℚ) f)
    (c : ℂ) (z : Ix κ → ℂ) (hc : c ≠ 0) :
    starRingEnd ℂ (secFun b (c • z)) * secFun b' (c • z) * (wgt m n (c • z) : ℂ) =
      starRingEnd ℂ (secFun b z) * secFun b' z * (wgt m n z : ℂ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResSym».«gramFun_smul» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_gramFun_smul_d9b70ec9ce8f
