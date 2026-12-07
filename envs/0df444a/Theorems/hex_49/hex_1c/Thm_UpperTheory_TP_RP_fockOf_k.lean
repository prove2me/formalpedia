-- Prove2me | Theorems.hex_49.hex_1c.Thm_UpperTheory_TP_RP_fockOf_k
-- name    : UpperTheory.TP.RP.fockOf_k
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:31:25.921124+00:00
-- url     : https://prove2.me/theorems/491c9898-22ac-595a-b341-fff62335e5e7
-- title:
--   RP: fock Of k
-- statement:
--   The RP construction uses the fock Of k property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/GRPFockOf.lean#L259-L299
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/GRPFockOf.lean#L259-L299

import Definitions.hex_90.hex_f3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_Frames
import Definitions.hex_27.hex_a5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_ExpFirst
import Definitions.hex_d5.hex_6c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_ExpSecond
import Definitions.hex_f7.hex_16.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_ExpSum
import Definitions.hex_1d.hex_ac.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_TprodNe
import Definitions.hex_08.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JmConjTranspose
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_2f.hex_dc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_GalTPDefs
import Definitions.hex_53.hex_10.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_ThetaBasicK
import Definitions.hex_be.hex_5d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_GRPFockOf
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open scoped TensorProduct Matrix Classical
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.RealLift UpperTheory.TP.RP
open UpperTheory.TP.RP.FockModelActions

theorem UpperTheory.TP.RP.fockOf_k :
    _root_.UpperTheory.TP.Tools_k → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (B : Base (maximalRealSubfield E) E) (n d : ℕ) (X : Spc (maximalRealSubfield E) E n) (W : Spc (maximalRealSubfield E) E d)
      (M : Model (UpperTheory.TP.cj E) X W) (χX χW : Chr (maximalRealSubfield E) E) (om : Rep (UpperTheory.TP.cj E) X W), _root_.GlobalTheory.ThK.IsPair_k B M χX χW om n 0 d 0 → 1 ≤ n → n ≤ d →
      ∀ (e : GlobalTheory.UnitaryBC.UA E n ≃ₜ* UA (UpperTheory.TP.cj E) X.J) (e' : GlobalTheory.UnitaryBC.UA E d ≃ₜ* UA (UpperTheory.TP.cj E) W.J), UpperTheory.TP.IsBr X e → UpperTheory.TP.IsBr W e' →
      ∀ (δ : E) (mX mW : InfinitePlace (maximalRealSubfield E) → ℤ), X.J = 1 → W.J = δ • (1 : Matrix (Fin d) (Fin d) E) → HasExp B.emb χX mX → HasExp B.emb χW mW →
      ∃ (Φ : Tens (maximalRealSubfield E) n 0 d 0 →ₗ[ℂ] SInf (maximalRealSubfield E) (Fin n × Fin d)) (a b : InfinitePlace (maximalRealSubfield E) → ℤ),
        Function.Injective Φ ∧ LinearMap.range Φ = M.Pol B.ψ B.emb ∧ (∀ w, 2 * a w = d + mW w) ∧ (∀ w, 2 * b w = n + mX w) ∧
        (∀ k ∈ GlobalTheory.UnitaryBC.infU E n, ∀ T, Acts (evI (maximalRealSubfield E)) (om (e k, 1)) (Φ T)
          (Φ (PiTensorProduct.map (fun w => (act1 (a w) (GlobalTheory.UnitaryBC.cEmb (B.emb w).1 k) : Module.End ℂ (PP n d))) T))) ∧
        ∀ k ∈ GlobalTheory.UnitaryBC.infU E d, ∀ T, Acts (evI (maximalRealSubfield E)) (om (1, e' k)) (Φ T)
          (Φ (PiTensorProduct.map (fun w => (act2 (b w) (GlobalTheory.UnitaryBC.cEmb (B.emb w).1 k) : Module.End ℂ (PP n d))) T)) := by sorry
