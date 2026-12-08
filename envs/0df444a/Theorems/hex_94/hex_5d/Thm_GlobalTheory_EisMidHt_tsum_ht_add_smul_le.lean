-- Prove2me | Theorems.hex_94.hex_5d.Thm_GlobalTheory_EisMidHt_tsum_ht_add_smul_le
-- name    : GlobalTheory.EisMidHt.tsum_ht_add_smul_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:11:16.319955+00:00
-- url     : https://prove2.me/theorems/945d8ee3-92f8-521f-acc4-9bfa1cf4ad09
-- title:
--   Eis Mid Ht: tsum ht add smul le
-- statement:
--   The Eis Mid Ht construction uses the tsum ht add smul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinHeightLowerBound.lean#L22-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinHeightLowerBound.lean#L22-L92

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_d8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeVectorContentIdealNormProductStatement
import Definitions.hex_37.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanNormWittColumnTranslateStatement
import Definitions.hex_f0.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameFirstColumnNonzeroOrthogonalStatement
import Definitions.hex_ca.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeHeightUniformLowerBoundStatement
import Definitions.hex_73.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealNormWeightedCountBoundStatement
import Definitions.hex_29.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinHeightLowerBound
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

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
open GlobalTheory GlobalTheory.EisMidHt

theorem GlobalTheory.EisMidHt.tsum_ht_add_smul_le : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E) (L : Submodule (𝓞 E) (Fin n → E))
    (a : GL (Fin n) (AF F ⊗[F] E)) (h : GAd σ J → ℝ), HidaSetting σ J X Y L a h →
      ∀ s : ℝ, 2 < s → ∃ C : ℝ, ∀ y : Fin n → E, y ≠ 0 → hE σ J (GlobalTheory.EisMidHt.firstColumn X) y = 0 →
        hE σ J (GlobalTheory.EisMidHt.firstColumn Y) y = 0 →
        ∑' c : E, ENNReal.ofReal (GlobalTheory.EisMidHt.ht L a (GlobalTheory.EisMidHt.adVec F (y + c • GlobalTheory.EisMidHt.firstColumn X)) ^ (-s)) ≤
          ENNReal.ofReal C * ENNReal.ofReal (GlobalTheory.EisMidHt.ht L a (GlobalTheory.EisMidHt.adVec F y) ^ (1 - s)) := by sorry
