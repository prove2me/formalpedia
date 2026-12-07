-- Prove2me | Theorems.hex_7a.hex_14.Thm_GlobalTheory_SiegelIsotr_hTens_isotr
-- name    : GlobalTheory.SiegelIsotr.hTens_isotr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:58:45.728916+00:00
-- url     : https://prove2.me/theorems/7a14a610-0b1d-5719-b31a-3207843f93bc
-- title:
--   Siegel Isotr: h Tens isotr
-- statement:
--   The Siegel Isotr construction uses the h Tens isotr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAdaptedMatrixPhaseIdentity.lean#L45-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAdaptedMatrixPhaseIdentity.lean#L45-L72

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgFormApply
import Definitions.hex_84.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulIncMLagP
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedMatrixPhaseIdentity
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_c4.hex_1e.Thm_GlobalTheory_OddRank_col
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.SiegelIsotr
variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (c : S →ₐ[R] S)

theorem GlobalTheory.SiegelIsotr.hTens_isotr {d d₁ n : ℕ} (JA : Matrix (Fin d) (Fin d) S) (J : Matrix (Fin n) (Fin n) S)
    (ι : Matrix (Fin d) (Fin d₁) S) (w : Fin d → S)
    (h1 : ιᵀ * JA * (col w).map c = 0) (h2 : (col w)ᵀ * JA * ι.map c = 0) (h3 : (col w)ᵀ * JA * (col w).map c = 0)
    (Z Z' : Matrix (Fin d₁) (Fin n) S) (Y Y' : Fin n ⊕ Fin n → S) :
    GlobalTheory.WeilM.hTens c JA (GlobalTheory.WeilM.dbl J)
      (ι * (Z * (GlobalTheory.WeilM.diagCols (Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n) S)ᵀ) + Matrix.vecMulVec w Y)
      (ι * (Z' * (GlobalTheory.WeilM.diagCols (Fin n) : Matrix (Fin n ⊕ Fin n) (Fin n) S)ᵀ) + Matrix.vecMulVec w Y') = 0 := by sorry
