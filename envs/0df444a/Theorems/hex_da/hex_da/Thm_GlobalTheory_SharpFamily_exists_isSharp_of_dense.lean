-- Prove2me | Theorems.hex_da.hex_da.Thm_GlobalTheory_SharpFamily_exists_isSharp_of_dense
-- name    : GlobalTheory.SharpFamily.exists_isSharp_of_dense
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:29:08.556966+00:00
-- url     : https://prove2.me/theorems/dadaf4a9-e997-542d-82a8-5d7563f87f08
-- title:
--   Sharp Family: exists is Sharp of dense
-- statement:
--   The Sharp Family construction uses the exists is Sharp of dense property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsEighthPowerPrincipalSiegelOfDense.lean#L27-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsEighthPowerPrincipalSiegelOfDense.lean#L27-L73

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_bf.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DenseE8SharpAfterAdjoiningAllMatricesStatement
import Definitions.hex_f8.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_E8SharpFamilyMatrixRelationsDenseStatement
import Definitions.hex_a1.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelAdjointPrimitiveOfDenseEighthPowersStatement
import Definitions.hex_7a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianSchemeEighthPowerOfMatrixActionStatement
import Definitions.hex_4c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSymmetricBiadditiveBundleEighthPowerStatement
import Definitions.hex_ad.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleDiagonalBiadditiveOfE8FormStatement
import Definitions.hex_35.hex_81.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfBiadditiveSliceTrivialEighthPowerStatement
import Definitions.hex_69.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelOnFactorOfEighthPowerAbelianSchemeStatement
import Definitions.hex_a0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CommutatorPairingE8SharpLevelPointsStatement
import Definitions.hex_9e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilPairingDiagonalBundleOfEighthPowerFormStatement
import Definitions.hex_8f.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsEighthPowerPrincipalSiegelOfDense
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.SharpFamily

theorem GlobalTheory.SharpFamily.exists_isSharp_of_dense : Out.Laws → Out.Laws2 → (∀ (S : Scheme.{0}) (P : Out.PolAV S) (M : LB P.A.left), M.IsLB → ∃ t : LB.Gen (Theta P.A M), t.IsGen) → ∀ (h g : ℕ) (W : Matrix (Fin 8) (Fin 8) ℤ) (J : Type) (a : J → Matrix (Fin 8) (Fin 8) ℤ) (bas : (Fin (2 * g) → ℤ) ≃ₗ[ℤ] (Fin 8 → (Fin h ⊕ Fin h → ℤ))), IsE8 W → IsSharpBasis W bas → (∀ u v, ∃ j, a j = Matrix.single u v 1) → ∀ (k : ℕ) (o : Type) [CommRing o] (b : TBase o k) (em : o →+* ℂ) (S : Scheme.{0}) [IsLocallyNoetherian S] [IsReduced S] (s : S ⟶ Sp o) (t : TObj g k J b s), Odd k → Dense (fromSet em (SharpClass (b := b) W a bas em) t) → ∃ c : SiegPre h k (b.ζ : o) s, c.Principal ∧ IsSharp W a bas t c := by sorry
