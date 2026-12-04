-- Prove2me | Theorems.hex_5e.hex_9b.Thm_GlobalTheory_Dict_DiagFree_thP_phi_eq_thP_phiF
-- name    : GlobalTheory.Dict.DiagFree.thP_phi_eq_thP_phiF
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T12:34:10.820154+00:00
-- url     : https://prove2.me/theorems/5e9b2990-2bd5-5429-9dca-28c00f278de0
-- title:
--   Diag Free: th P phi eq th P phi F
-- statement:
--   The Diag Free construction uses the th P phi eq th P phi F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ThetaSeriesLowerRowsZeroEqFreeLowerRows.lean#L72-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ThetaSeriesLowerRowsZeroEqFreeLowerRows.lean#L72-L139

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
import Definitions.hex_2a.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaSeriesTestFunctionHolomorphicWeight
import Definitions.hex_be.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelTestFunctionFiniteSumEquivariant
import Definitions.hex_f4.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaVacuumUnitaryColumnChangeUnitFactorStatement
import Definitions.hex_a6.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaHeisenbergUnitaryColumnChangeStatement
import Definitions.hex_28.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsRowHighestHarmonicPolyDerivUnitaryActionStatement
import Definitions.hex_aa.hex_39.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCmFieldGeneratorAtPrimesDividingStatement
import Definitions.hex_32.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualLatticeDiagonalUnitaryPatchedStandardStatement
import Definitions.hex_94.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SumMovedVacuumTranslatesEqFreeRowTestFunctionStatement
import Definitions.hex_bf.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_L2NormFundamentalDomain
import Definitions.hex_d3.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaSeriesLowerRowsZeroEqFreeLowerRows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.DiagFree
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ} {X : Data E r}
  {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ}

theorem GlobalTheory.Dict.DiagFree.thP_phi_eq_thP_phiF : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (g q0 : ℕ) (hr : X.p0 + q0 = r) (bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ) (idx : Fin g ≃ X.Ψ × Fin r) (n : ℕ), IsSympl X bas → Even n → ∀ (D : SW.Level X) (hn : r ≤ n) (M : ℕ) (𝔐 𝔍 : Ideal (𝓞 E)), 0 < M → (M : 𝓞 E) ∈ D.𝔪 → D.𝔪 = 𝔐 * 𝔍 → IsCoprime 𝔐 𝔍 → ∀ v₀ : Lt E r → TF n g, (∀ L ∈ D.lats, IsVac X bas D.w (tens (stdL E n) (D.sh L)) (v₀ L)) → ∀ (k : X.Ψ → Fin q0 → ℕ) (k' : X.Ψ → Fin X.p0 → ℕ), ∀ Λ ∈ Vset E n M, ∀ P ∈ Harm.rowHighest ℂ k k', ∃ Λ' ∈ Vset E n M, ∃ P' ∈ Harm.rowHighest ℂ k k', ∀ L ∈ D.lats, ∀ x ∈ X.dom, thP X hr bas idx (D.phi bas hn v₀ L Λ) P x = thP X hr bas idx (phiF bas D 𝔐 hn v₀ L Λ') P' x := by sorry
