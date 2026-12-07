-- Prove2me | Theorems.hex_6e.hex_e2.Thm_GlobalTheory_FockTransv_transv_frames
-- name    : GlobalTheory.FockTransv.transv_frames
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:25:15.026663+00:00
-- url     : https://prove2.me/theorems/6ee2c336-a0f8-54bd-a662-e48add3368c3
-- title:
--   Fock Transv: transv frames
-- statement:
--   The Fock Transv construction uses the transv frames property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairExistsArchimedeanTranslates.lean#L67-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairExistsArchimedeanTranslates.lean#L67-L155

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_20.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueArchimedeanMatrixAdeleExtensionOfCom
import Definitions.hex_a9.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealScalarArchimedeanAdeleSmulMatrixRealPlace
import Definitions.hex_00.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanTraceSymplecticFormOrthonormalFrames
import Definitions.hex_5a.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFockVacuumGaussianFrames
import Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanEigenOrthonormalFrameExists
import Definitions.hex_44.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairExistsArchimedeanTranslates
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.FockTransv
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.FockVacuum
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.FockTransv.transv_frames (σ : E →ₐ[F] E) {α β κ : Type}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype κ] {P Q R S : ℕ}
    (τ : ∀ w : InfinitePlace F, EmbOver E w) (JA : Matrix α α (AE F E)) (JB : Matrix β β (AE F E))
    (d : Darboux (symp (R := AF F) (cA σ) (-1) JA JB) κ) (a₀ b₀ : ℂ) (A : InfinitePlace F → Matrix α (Ix P Q) ℂ)
    (C : InfinitePlace F → Matrix β (Ix R S) ℂ) (hCM : IsCMExt F E σ) (hFr : Framed τ JA JB a₀ b₀ A C)
    (ε : InfinitePlace F → ℤˣ) (v : κ → mixedEmbedding.mixedSpace F) :
    ∃ (u u' : Matrix α β (AE F E)) (c : InfinitePlace F → Matrix (Ix P Q) (Ix R S) ℂ), At (evI F) u ∧ At (evI F) u' ∧
      (∀ w, u.map (piInf (τ w)) = A w * c w * (C w)ᵀ) ∧
      (∀ w, u'.map (piInf (τ w)) = A w * cplxS ε P Q R S c w * (C w)ᵀ) ∧
      (∀ i, evI F ((d.e u).1 i) = 0) ∧ ∀ i, evI F ((d.e u').1 i) = v i := by sorry
