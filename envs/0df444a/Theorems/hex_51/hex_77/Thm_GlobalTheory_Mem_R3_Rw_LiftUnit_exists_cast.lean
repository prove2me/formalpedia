-- Prove2me | Theorems.hex_51.hex_77.Thm_GlobalTheory_Mem_R3_Rw_LiftUnit_exists_cast
-- name    : GlobalTheory.Mem.R3.Rw.LiftUnit.exists_cast
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T12:21:25.315134+00:00
-- url     : https://prove2.me/theorems/51779e61-eb6e-5b9a-99f1-f817c0224ab2
-- title:
--   Lift Unit: exists cast
-- statement:
--   The Lift Unit construction uses the exists cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCoefficientMapsAgreeRootOfUnityEnlarged.lean#L21-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCoefficientMapsAgreeRootOfUnityEnlarged.lean#L21-L48

import Mathlib
import Definitions.hex_f2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOmPinsLev
import Definitions.hex_34.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsIntegralOfLine
import Definitions.hex_61.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseWeightEqForcedLiftWeight
import Definitions.hex_a8.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReferenceTupleLiftFormsPassToCoeffEnlargement
import Definitions.hex_f3.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TameCharactersTypePrimesEqOfExtension
import Definitions.hex_6e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StarMulSelfOfPair
import Definitions.hex_ba.hex_64.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoefficientMapsAgreeRootOfUnityEnlarged
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_a6.hex_73.Thm_GlobalTheory_Mem_RowCoord_exists_cast
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a1.hex_f3.Thm_GlobalTheory_UnifUniq_exists_cast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Rw.LiftUnit
open Formalism.DivisionValues Formalism.L2.Col

theorem GlobalTheory.Mem.R3.Rw.LiftUnit.exists_cast {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] [StarRing K] {ι : Type} [Fintype ι]
    {a n : ℕ} (h : n = a) (emb : ι → E →+* K) (lam : ι → DomWeight a) (lam' : ι → DomWeight n)
    (hw : ∀ τ (i : Fin a) (i' : Fin n), (i : ℕ) = i' → (lam τ).w i = (lam' τ).w i') :
    ∃ e0 : VV K lam' ≃ₗ[K] VV K lam,
      (∀ (σ : K →+* ℂ) v, HEq (MvPolynomial.map σ (e0 v).1) (MvPolynomial.map σ v.1)) ∧
      (∀ i j, (bVV K lam).repr (e0 (bVV K lam' i)) j ∈ cmMax K) ∧
      (∀ x y, pairVr emb lam 1 (e0 x) (e0 y) = pairVr emb lam' 1 x y) ∧
      (∀ γ : GL (Fin a) E, ∃ g, MatEq γ g ∧ ∀ v, e0 (rhoVr emb lam' g v) = rhoVr emb lam γ (e0 v)) ∧
      ∀ L L', (∀ x, x ∈ L ↔ (fun i => x (Fin.cast h i)) ∈ L') →
        (nabAtr emb lam' L').map ((e0 : VV K lam' →ₗ[K] VV K lam).restrictScalars (𝓞 K)) = nabAtr emb lam L := by sorry
