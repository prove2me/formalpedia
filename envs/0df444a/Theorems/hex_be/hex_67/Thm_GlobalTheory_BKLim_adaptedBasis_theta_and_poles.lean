-- Prove2me | Theorems.hex_be.hex_67.Thm_GlobalTheory_BKLim_adaptedBasis_theta_and_poles
-- name    : GlobalTheory.BKLim.adaptedBasis_theta_and_poles
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:49:46.140961+00:00
-- url     : https://prove2.me/theorems/be67be5d-9765-54f3-aa02-97d830d660c1
-- title:
--   BKLim: adapted Basis theta and poles
-- statement:
--   The BKLim construction uses the adapted Basis theta and poles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdaptedBasisThetaGaloisFixedPoles.lean#L33-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdaptedBasisThetaGaloisFixedPoles.lean#L33-L151

import Mathlib
import Definitions.hex_5f.hex_84.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TrivIsCr
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_c5.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AcrisTorsionFreeComplete
import Definitions.hex_92.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DeRhamPotSemistable_a8a97212175ac1d0
import Definitions.hex_70.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasisDeRhamBreuilKisinStatement
import Definitions.hex_99.hex_68.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaAinfPeriodPowNeZeroStatement
import Definitions.hex_71.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPreframeBoundedPolesStatement
import Definitions.hex_f1.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BdRPlusIsDomainBdRIsField
import Definitions.hex_a3.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodRingsGaloisActionLawsFrobeniusComm
import Definitions.hex_f8.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeAdaptedBasisInvariantMatrixRatioStatement
import Definitions.hex_b0.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaGaloisFixedOfCongrBreuilKisinStatement
import Definitions.hex_ae.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWittPowerSeriesApproxMatrixBdRPlusStatement
import Definitions.hex_e6.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ApproxBdRPlusFilMatrixMulStatement
import Definitions.hex_80.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GaloisTauPowFrameAinfStatement
import Definitions.hex_d6.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeAdaptedBasisGaloisActionBdRPlusStatement
import Definitions.hex_7f.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusMatrixComatrixDivisibleStatement
import Definitions.hex_12.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinPowDvdOfBdRPlusDvdStatement
import Definitions.hex_f9.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeTateOperatorOfGaloisRelationsStatement
import Definitions.hex_b2.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TransportMatrixIdentityInjectiveRingHomStatement
import Definitions.hex_2a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdaptedBasisThetaGaloisFixedPoles
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc GlobalTheory.Pst GlobalTheory.BKLim GlobalTheory.Cong Matrix
open scoped Formalism.Per NNReal
noncomputable section

theorem GlobalTheory.BKLim.adaptedBasis_theta_and_poles : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (τ : Ainf l), bk.IsPer τ → ∀ (C : Core l), C.InvdR → ∀ (N d : ℕ) (ρ : ↥(GK K) → Matrix (Fin d) (Fin d) (ℤ_[l])) (F : Frame bk N d ρ) (Y : Matrix (Fin d) (Fin d) (Ainf l)), F.IsDR → Y.map (inclW l) = inclW l τ ^ N • F.T → ∀ H : Hodge C (bk.ev bk.E) (fun g => (ρ g).map (zOm l)) K, (∀ (g : ↥(GK K)) (z : ℂ_[l]), IsZ bk g z → ∃ u : Matrix (Fin d) (Fin d) (ℂ_[l]), u * Y.map ((Per.θD l).comp (aDp l)) = Y.map ((Per.θD l).comp (aDp l)) * (F.ε g).map ((Per.θD l).comp (aDp l)) ∧ u * H.V.map (Per.θD l) = H.V.map (Per.θD l) * Matrix.diagonal fun i => z ^ ((H.p i : ℤ) - H.q)) ∧ ∀ N₀ : ℕ, N₀ ≤ N → (∀ i, |(H.p i : ℤ) - H.q| ≤ N₀) → (∀ i j, bk.E ^ (N - N₀) ∣ F.A i j) ∧ ∀ i j, bk.E ^ (N - N₀) ∣ F.A' i j := by sorry
