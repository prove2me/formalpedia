-- Prove2me | Theorems.hex_55.hex_cb.Thm_GlobalTheory_HTLat_phiAt_vp_sub_eq
-- name    : GlobalTheory.HTLat.phiAt_vp_sub_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:39:36.788485+00:00
-- url     : https://prove2.me/theorems/55cbd2b0-c7c1-52e0-ba16-d93adf9ea467
-- title:
--   HTLat: phi At vp sub eq
-- statement:
--   The HTLat construction uses the phi At vp sub eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HodgeTateLatticePointFinrankTateModule.lean#L77-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/HodgeTateLatticePointFinrankTateModule.lean#L77-L96

import Mathlib
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_89.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsWeilChar
import Definitions.hex_87.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateFreeOfCard
import Definitions.hex_37.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectivePairTOfLev
import Definitions.hex_b9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullbackDegPreStrictLineBundleIso
import Definitions.hex_bf.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCoreOfIsAbelianScheme
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_RosatiAdjOfPoints
import Definitions.hex_b1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ValuationCoeEqNorm
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_d7.hex_77.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_HtCharOfIsUnit
import Definitions.hex_77.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HodgeTateLatticePointFinrankTateModule
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ChTor GlobalTheory.EigenSplit
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HTLat
variable {O C : Type} [CommRing O] [Field C] [Algebra O C]
  {U : Type} [AddCommGroup U] [Module C U] [Module O U] [IsScalarTower O C U] {N : ℕ}
  (v : Valuation C ℝ≥0)
variable {U' : Type} [AddCommGroup U'] [Module C U'] [Module O U'] [IsScalarTower O C U']

theorem GlobalTheory.HTLat.phiAt_vp_sub_eq (p : ℕ) (al : U →ₗ[C] U') {U₁ : Submodule C U} {j : ℕ}
    (F F' : AdaptedFrame (LinearMap.ker al ⊓ U₁) U₁ N j) (h : ∀ i, step C F'.f i = step C F.f i)
    (LW LW' : Submodule O U) (Lom Lom' : Submodule O U') (lam : Fin N → ℝ)
    (hW : ∀ k : Fin N, (k : ℕ) < j → grNorm v LW F.f k ≠ 0 ∧ grNorm v LW' F.f k ≠ 0)
    (hom : ∀ k : Fin N, j ≤ k → grNorm v Lom (al ∘ F.f) k ≠ 0 ∧ grNorm v Lom' (al ∘ F.f) k ≠ 0) :
    phiAt_vp p v al LW Lom F'.f j lam - phiAt_vp p v al LW' Lom' F'.f j lam =
      phiAt_vp p v al LW Lom F.f j lam - phiAt_vp p v al LW' Lom' F.f j lam := by sorry
