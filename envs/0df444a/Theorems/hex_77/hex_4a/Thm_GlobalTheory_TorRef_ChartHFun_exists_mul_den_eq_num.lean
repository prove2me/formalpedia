-- Prove2me | Theorems.hex_77.hex_4a.Thm_GlobalTheory_TorRef_ChartHFun_exists_mul_den_eq_num
-- name    : GlobalTheory.TorRef.ChartHFun.exists_mul_den_eq_num
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T17:33:49.824429+00:00
-- url     : https://prove2.me/theorems/774a26a9-8142-5294-b831-5a0977911b84
-- title:
--   Chart HFun: exists mul den eq num
-- statement:
--   The Chart HFun construction uses the exists mul den eq num property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConeLinearFormPositivity.lean#L124-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConeLinearFormPositivity.lean#L124-L186

import Mathlib
import Definitions.hex_a4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TraitOrdOfTraitOrdPt
import Definitions.hex_d7.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelFormAlongDvr
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_1c.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCdvrMkLeContinuum
import Definitions.hex_12.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_RegKrull
import Definitions.hex_87.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalizationAtPrimeIsDiscreteValuationRingOfHeig
import Definitions.hex_45.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConeLinearFormPositivity
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef GlobalTheory.Cartier
open GlobalTheory GlobalTheory.TorRef GlobalTheory.TorRef.ChartHFun
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {R : Type} [CommRing R] [IsDomain R]
  [IsLocalRing R]

theorem GlobalTheory.TorRef.ChartHFun.exists_mul_den_eq_num (t : SAB H (Sp R)) (P : PELUnif (maximalIdeal R) t) {m : ℕ}
    (γ : Fin m → LinearMap.BilinForm ℤ P.D.toPre.X) (ℓ : LinearMap.BilinForm ℤ P.D.toPre.X →ₗ[ℤ] ℤ) (hCN : IsCN R)
    (hIn : InCone P.D.toPre γ)
    (hpos : ∀ be : LinearMap.BilinForm ℤ P.D.toPre.X, (∀ y z, be y z = be z y) → ∀ c : Fin m → ℝ, (∀ i, 0 ≤ c i) →
      toReal be = ∑ i, c i • toReal (γ i) → 0 ≤ ℓ be)
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℤ P.D.toPre.X) (r : P.D.toPre.X → R)
    (hr : ∀ y, PsiCoord P.D.toPre y (r y) ∧ r y ≠ 0) :
    ∃ h : R, h * denF P.D.toPre r b (fun i j => ℓ (elemForm b i j)) = numF P.D.toPre r b (fun i j => ℓ (elemForm b i j)) := by sorry
