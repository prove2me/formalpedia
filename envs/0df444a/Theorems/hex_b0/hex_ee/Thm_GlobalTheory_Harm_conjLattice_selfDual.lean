-- Prove2me | Theorems.hex_b0.hex_ee.Thm_GlobalTheory_Harm_conjLattice_selfDual
-- name    : GlobalTheory.Harm.conjLattice_selfDual
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:37:59.119987+00:00
-- url     : https://prove2.me/theorems/b0eedb00-1173-5c6e-b6d9-d7977698406d
-- title:
--   Harm: conj Lattice self Dual
-- statement:
--   The Harm construction uses the conj Lattice self Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsShortHarmonicFamilyLinear.lean#L72-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsShortHarmonicFamilyLinear.lean#L72-L95

import Mathlib
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_26.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowHighestLeSpanColWordComplex
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_TraceHermNondegenerate
import Definitions.hex_c1.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SpanGridPerpVecEqOrbitSpanOfLe
import Definitions.hex_20.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_L1NormRowBlockLeadingMinorProductLe
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_PushLettersIntCastOfIsHomogeneous
import Definitions.hex_68.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsShortHarmonicFamilyLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD
open ReciprocityTheory.ChartRestriction.G.TB (perpVec)
open GlobalTheory GlobalTheory.Harm
open GlobalTheory.MvPoly GlobalTheory.GridSize
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {Λ : Submodule (𝓞 E) (Fin n → E)}
open NumberField
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {Λ : Submodule (𝓞 E) (Fin n → E)}

theorem GlobalTheory.Harm.conjLattice_selfDual (hfg : Λ.FG)
    (hint : ∀ x ∈ Λ, ∀ y ∈ Λ, IsIntegral ℤ (_root_.ReciprocityTheory.ChartRestriction.G.FD.herm 1 x y))
    (hdual : ∀ x, (∀ y ∈ Λ, IsIntegral ℤ (_root_.ReciprocityTheory.ChartRestriction.G.FD.herm 1 x y)) → x ∈ Λ) :
    (_root_.GlobalTheory.Harm.conjLattice Λ).FG ∧
      (∀ x ∈ _root_.GlobalTheory.Harm.conjLattice Λ, ∀ y ∈ _root_.GlobalTheory.Harm.conjLattice Λ, IsIntegral ℤ (_root_.ReciprocityTheory.ChartRestriction.G.FD.herm 1 x y)) ∧
      ∀ x, (∀ y ∈ _root_.GlobalTheory.Harm.conjLattice Λ, IsIntegral ℤ (_root_.ReciprocityTheory.ChartRestriction.G.FD.herm 1 x y)) →
        x ∈ _root_.GlobalTheory.Harm.conjLattice Λ := by sorry
