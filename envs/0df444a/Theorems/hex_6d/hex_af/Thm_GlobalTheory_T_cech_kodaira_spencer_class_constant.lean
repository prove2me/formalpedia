-- Prove2me | Theorems.hex_6d.hex_af.Thm_GlobalTheory_T_cech_kodaira_spencer_class_constant
-- name    : GlobalTheory.T.cech_kodaira_spencer_class_constant
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:34:20.917027+00:00
-- url     : https://prove2.me/theorems/6dafcf9e-e6bf-5f4a-8cda-83486eb1ebd7
-- title:
--   T: cech kodaira spencer class constant
-- statement:
--   The T construction uses the cech kodaira spencer class constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/HodgeBundleWeights/ExistsConstantCechKodairaSpencerValue.lean#L56-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/HodgeBundleWeights/ExistsConstantCechKodairaSpencerValue.lean#L56-L57

import Definitions.hex_44.hex_9e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_TamagawaNumberSpecialUnitary
import Definitions.hex_4c.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamPairingPullback
import Definitions.hex_e4.hex_98.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_Hypotheses2
import Definitions.hex_4c.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamPairingPullbackStatement
import Definitions.hex_9e.hex_db.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_ExistsConstantCechKodairaSpencerValue
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
open GlobalTheory.FlagMod (ev frX frVec)
open GlobalTheory.FlagTan (psiSet HIx VIx TIx IsDef IsVert KSIso)
open ReciprocityTheory.ChartRestriction.G.PullbackSections (tv)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.LogPole
open scoped Classical
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cech_kodaira_spencer_class_constant : _root_.GlobalTheory.CovTop.Hypotheses'' → ∃ s : ℚ, s ≠ 0 ∧ ∀ (K : Type) [Field K] [CharZero K] (A : Over (Sp K)) [GrpObj A] (A' : Over (Sp (DualNumber K))) [GrpObj A'] (i : A.left ⟶ A'.left) (h : IsGrpPullback A A' (GlobalTheory.DeRham.epsRed K) i) (g : ℕ), IsAbelianScheme A → SmoothOfRelativeDimension g A.hom → IsAbelianScheme A' → SmoothOfRelativeDimension g A'.hom → ∀ (L : LB A.left), L.IsLB → ∀ ψ : LinearMap.BilinForm K (GlobalTheory.DeRham.HdR A), GlobalTheory.DeRham.IsPolForm (GlobalTheory.Cris.dp0 K) (𝟙 _) A L ψ → ∀ (n : ℕ) (u : Fin n → (epsR K ⟶ A)) (θ : Matrix (Fin n) (Fin n) K), (∀ a, IsTangent (u a)) → GlobalTheory.CechKS.IsCechKS A A' i L u θ → ∀ (hb : Fin n → GlobalTheory.DeRham.HdR A), (∀ b, GlobalTheory.DeRham.IsLieImage (hb b) (u b)) → ∀ f ∈ GlobalTheory.DeRham.Fil A, ∀ w : epsR K ⟶ A, IsLieComb (fun a => (s : K) * ∑ b, θ a b * ψ f (hb b)) u w → GlobalTheory.DeRham.IsKSValue h f w := by sorry
