-- Prove2me | Theorems.hex_c3.hex_91.Thm_GlobalTheory_Dict_Poisson_fourier_of_reps
-- name    : GlobalTheory.Dict.Poisson.fourier_of_reps
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:25:30.385142+00:00
-- url     : https://prove2.me/theorems/c391246c-3f8d-5b2d-82f2-025e2d883651
-- title:
--   Poisson: fourier of reps
-- statement:
--   The Poisson construction uses the fourier of reps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/FourierTranslatesVacuumRootsLevelPoints.lean#L38-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/FourierTranslatesVacuumRootsLevelPoints.lean#L38-L132

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_97.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeSelfDualSemicharacterIndex
import Definitions.hex_ec.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TensorLatticeVacuaExistUnique
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_42.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FourierTranslatesVacuumRootsLevelPoints
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.Poisson
open Matrix Complex NumberField GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory.SW.TensVac GlobalTheory.SW.TensLat
open scoped ComplexConjugate Real Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {w : E} {A A' : AddSubgroup (Matrix (Fin n) (Fin r) E)}

theorem GlobalTheory.Dict.Poisson.fourier_of_reps (idx : Fin g ≃ X.Ψ × Fin r) (hs : IsSympl X bas) (hn : Even n)
    (hA : Good X w A) (hA' : Good X w A') {p : TF n g} (hp : IsSB p)
    (hfix : ∀ u ∈ A, epsW X w u • heisG X bas u p = p) {ι : Type}
    (Y : ι → Matrix (Fin n) (Fin r) E) (hY : ∀ q, Y q ∈ A') (hY1 : ∀ q, epsW X w (Y q) = 1)
    (hinj : ∀ q q', Y q - Y q' ∈ A → q = q') (hsurj : ∀ y ∈ A', ∃ q, y - Y q ∈ A)
    {u : Matrix (Fin n) (Fin r) E} (hu : u ∈ A) (hu1 : epsW X w u = 1) :
    ∑ᶠ q, cexp (-(2 * Real.pi * I * ((∑ b, EF X (u b) (Y q b) : ℚ) : ℂ))) • heisG X bas (Y q) p =
      ((Nat.card ι : ℕ) : ℂ) • heisG X bas u (projA X bas w A' p) := by sorry
