-- Prove2me | Theorems.hex_a1.hex_f8.Thm_GlobalTheory_TopFlip_LinGlob_datum_of_placeModel
-- name    : GlobalTheory.TopFlip.LinGlob.datum_of_placeModel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T07:10:25.95281+00:00
-- url     : https://prove2.me/theorems/a1f821a0-e893-5061-a9c0-d0f0bed5f6f1
-- title:
--   Lin Glob: datum of place Model
-- statement:
--   The Lin Glob construction uses the datum of place Model property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegWLocalFunctionsThetaPureTensor.lean#L73-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NegWLocalFunctionsThetaPureTensor.lean#L73-L218

import Mathlib
import Definitions.hex_5c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMixModelB
import Definitions.hex_d2.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAwayUnitOfPowEqOne
import Definitions.hex_5c.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaussianDatumFlippedFiniteTensorBigRoute
import Definitions.hex_ea.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchrodingerThetaDatumHeisenbergOriented
import Definitions.hex_f2.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OrthogonalSumSelfDualExists
import Definitions.hex_38.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitIdempotentBaseFunctionIdentity
import Definitions.hex_be.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsAddEquivSymplecticCoordsOrientedModel
import Definitions.hex_10.hex_12.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LocPAAAndPrimesNe
import Definitions.hex_79.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegWLocalFunctionsThetaPureTensor
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_41.hex_9e.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_lin
import Theorems.hex_b4.hex_7b.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_lin
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_82.hex_9d.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_lin
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_df.hex_a4.Thm_GlobalTheory_BigTop_PtAt_Realised_sp
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta Formalism.L2.DIV IsDedekindDomain NumberField MeasureTheory Matrix
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest GlobalTheory.SqTop GlobalTheory.SqTower GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.ChainFr GlobalTheory.SquareDict GlobalTheory.SquareComm GlobalTheory.BigNZ GlobalTheory.FlipMatch GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA IsDatumB incM)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep Acts SInf At piW psiLoc chrW)
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.TopFlip
noncomputable section
open GlobalTheory GlobalTheory.TopFlip GlobalTheory.TopFlip.LinGlob
open GlobalTheory.BigDat GlobalTheory.WeilM GlobalTheory.BigDat.GraphHeis
variable {D : D7} {n d : ℕ} {Y : Spc D.host.F D.host.E n} {Z : Spc D.host.F D.host.E d}
variable {S X : HSp D} (p : Matrix (Fin n) (Fin d) (AE D) ≃ₗ[AE D] WO S X)
set_option maxHeartbeats 1600000
open Classical

theorem GlobalTheory.TopFlip.LinGlob.datum_of_placeModel (M : Model D.sp.cm.sig Y Z) {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1))
    (hstd : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsStd ψ) (hG : M.IsGood ψ)
    (hs : ∀ u w, symp (R := AF D.host.F) (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.cA D.sp.cm.sig) (-1) (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.incM D.host.F Y.J)
      (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.incM D.host.F Z.J) u w = symplO S X (p u) (p w))
    {LS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E)} {LX : Submodule (𝓞 D.host.E) (Fin X.rank → D.host.E)}
    (hS : IsSelfDualC S LS) (hX : IsSelfDualC X LX) {κ : Type} (P : Finset κ) (pl : κ → Pl D.host.F) (hpl : Set.InjOn pl P)
    (a : κ → AE D) (ha : ∀ w ∈ P, IsSplitIdem D (a w) ∧
      a w + cA D (a w) = algebraMap (AF D.host.F) (AE D) (GlobalTheory.LatVac.liftV (pl w) 1))
    {ε : AE D} (hεs : ε = ∑ w ∈ P, a w) (hεw : ∀ w ∈ P, ε * a w = a w) (hinf : infPart D ε = 0)
    (hlat : ∀ w ∈ P, ∀ u, At (evFin D.host.F (pl w)) u → p u ∈ latO S X (LS : Set _) (LX : Set _) (fun _ => True) →
      u ∈ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.latAtV Y Z (pl w))
    (C : κ → Type) [∀ w, TopologicalSpace (C w)] [∀ w, AddGroup (C w)] (lin : ∀ w, WO S X → C w)
    (ladd : ∀ w x y, lin w (x + y) = lin w x + lin w y) (lon : ∀ w ∈ P, ∀ z, ∃ x, IsHalf (a w) x ∧ lin w x = z)
    (lsm : ∀ w ∈ P, ∀ x, lin w (a w • x) = lin w x)
    (lne : ∀ w ∈ P, ∀ w' ∈ P, w' ≠ w → ∀ x, IsHalf (a w) x → lin w' x = 0)
    (I : ∀ w, ((Fin n × Fin d → Fv D.host.F (pl w)) → ℂ) →ₗ[ℂ] (C w → ℂ))
    (hI : ∀ w ∈ P, IsLagrModel M ψ (pl w) {u | IsHalf (a w) (p u)} {u | IsHalf (cA D (a w)) (p u)} (fun u => lin w (p u)) (I w))
    {f₀ : WO S X → ℂ} {T : (WO S X → ℂ) →ₗ[ℂ] (WO S X → ℂ)}
    (hT : IsPlaceModel ψ (symplO S X) (heisO ψ S X) ε (latO S X (LS : Set _) (LX : Set _) fun _ => True) 1 f₀ T)
    {f : SInf D.host.F (Fin n × Fin d)} (hf : GlobalTheory.SquareAgree.IsDatum M ψ p (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure f M.vac) f₀)
    (φ : ∀ v : Pl D.host.F, (Fin n × Fin d → Fv D.host.F v) → ℂ) (hφ : ∀ v, φ v ∈ GlobalTheory.WeilM.SB _)
    (hφ' : ∀ v, (∀ w ∈ P, pl w ≠ v) → φ v = M.vac v) :
    GlobalTheory.SquareAgree.IsDatum M ψ p (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.pure ((∏ w ∈ P, I w (M.vac _) 0) • f) φ)
      (T fun x => if IsHalf ε x then ∏ w ∈ P, I w (φ (pl w)) (lin w x) else 0) := by sorry
