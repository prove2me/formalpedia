-- Prove2me | Theorems.hex_88.hex_81.Thm_GlobalTheory_EisMidHt_LowBd_normInf_adVec_eq
-- name    : GlobalTheory.EisMidHt.LowBd.normInf_adVec_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:08:38.226486+00:00
-- url     : https://prove2.me/theorems/88811951-d02a-5036-a779-c7355cdccb28
-- title:
--   Low Bd: norm Inf ad Vec eq
-- statement:
--   The Low Bd construction uses the norm Inf ad Vec eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeHeightUniformLowerBound.lean#L58-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeHeightUniformLowerBound.lean#L58-L68

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_d8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeVectorContentIdealNormProductStatement
import Definitions.hex_ce.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeHeightUniformLowerBound
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.EisMidHt GlobalTheory.EisMidHt.LowBd
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}

theorem GlobalTheory.EisMidHt.LowBd.normInf_adVec_eq (h : IsCMExt F E σ) (a : GL (Fin n) (AF F ⊗[F] E)) (w : InfinitePlace F)
    (τ : EmbOver E w) (y : Fin n → E) :
    normInf a w (fun i => compInf F E w (adVec F y i)) =
      ∑ j, ‖((((Formalism.UG.bc (compInf F E w) a)⁻¹ : GL (Fin n) (w.Completion ⊗[F] E)).1.map (infEmb τ)) *ᵥ
        fun k => τ.1 (y k)) j‖ ^ 2 := by sorry
