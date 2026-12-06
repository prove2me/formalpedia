-- Prove2me | Theorems.hex_c5.hex_fa.Thm_GlobalTheory_SplitGenus_exists_projector
-- name    : GlobalTheory.SplitGenus.exists_projector
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T20:09:10.456988+00:00
-- url     : https://prove2.me/theorems/c5fa16ce-8687-5d49-ba67-252bf4faf2fc
-- title:
--   Split Genus: exists projector
-- statement:
--   The Split Genus construction uses the exists projector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/HermitianLatticeSignatureSplitOfIndefinite.lean#L219-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/HermitianLatticeSignatureSplitOfIndefinite.lean#L219-L264

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_7c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSplitLatticeDatumEverySignatureStatement
import Definitions.hex_fa.hex_28.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoprimeScaledIsometrySameSignatureStatement
import Definitions.hex_17.hex_30.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsUnitaryConjSplitLatticeOfLocalStatement
import Definitions.hex_05.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsotropicOfIndefinite
import Definitions.hex_b8.hex_09.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TransvectionIdentitiesUnitary
import Definitions.hex_d8.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LandherrSelfDual
import Definitions.hex_ce.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianLatticeSignatureSplitOfIndefinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompRat GlobalTheory.HermModel
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.SplitGenus
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {H : Host E}

theorem GlobalTheory.SplitGenus.exists_projector (D₀ : Datum H) (G : Matrix (Fin r) (Fin r) E) (φ₀ : D₀.La →ₗ[𝓞 E] (Fin r → E))
    (hinj : Function.Injective φ₀) (hspan : Submodule.span E (Set.range φ₀) = ⊤)
    (hG : ∀ a b, FD.cc (G a b) = G b a)
    (hEF : ∀ x y, ((D₀.EF x y : ℤ) : ℚ) = Algebra.trace ℚ E ((H.rt : E) * FD.herm G (φ₀ x) (φ₀ y)))
    (Lp Lm : Submodule (𝓞 E) D₀.La) (hc : IsCompl Lp Lm) (ho : ∀ a ∈ Lp, ∀ b ∈ Lm, D₀.EF a b = 0) :
    ∃ π : Matrix (Fin r) (Fin r) E, π * π = π ∧ (∀ v w, FD.herm G (π *ᵥ v) w = FD.herm G v (π *ᵥ w)) ∧
      (∀ y, π *ᵥ φ₀ y ∈ LinearMap.range φ₀) ∧ (∀ y, π *ᵥ φ₀ y = φ₀ y ↔ y ∈ Lp) ∧
      ∀ y, π *ᵥ φ₀ y = 0 → y ∈ Lm := by sorry
