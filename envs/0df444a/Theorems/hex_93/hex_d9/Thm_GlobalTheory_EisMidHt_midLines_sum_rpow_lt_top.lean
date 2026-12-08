-- Prove2me | Theorems.hex_93.hex_d9.Thm_GlobalTheory_EisMidHt_midLines_sum_rpow_lt_top
-- name    : GlobalTheory.EisMidHt.midLines_sum_rpow_lt_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T04:19:21.464288+00:00
-- url     : https://prove2.me/theorems/93d98bb2-0341-58bc-b8a1-e06b22258b20
-- title:
--   Eis Mid Ht: mid Lines sum rpow lt top
-- statement:
--   The Eis Mid Ht construction uses the mid Lines sum rpow lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinLineRepsSum.lean#L22-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EisensteinLineRepsSum.lean#L22-L131

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaHeightAdaptedLatticeStatement
import Definitions.hex_ce.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinHeightSmulInvariantStatement
import Definitions.hex_a2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameLatticeAdaptedBasisStatement
import Definitions.hex_1b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaHeightAdaptedStatement
import Definitions.hex_91.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameLineCosetRepresentativesStatement
import Definitions.hex_9a.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicLineCosetRepresentativesStatement
import Definitions.hex_33.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinLineRepsSum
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

theorem GlobalTheory.EisMidHt.midLines_sum_rpow_lt_top : GlobalTheory.Published.EisensteinIsotropicLine → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E) (L : Submodule (𝓞 E) (Fin n → E))
    (a : GL (Fin n) (AF F ⊗[F] E)) (h : GAd σ J → ℝ), HidaSetting σ J X Y L a h →
      ∀ Yr : Set (Fin n → E), GlobalTheory.EisMidHt.IsLineReps σ J (GlobalTheory.EisMidHt.firstColumn X) (GlobalTheory.EisMidHt.firstColumn Y) Yr →
      ∀ s : ℝ, (n : ℝ) - 3 < s → ∑' y : Yr, ENNReal.ofReal (GlobalTheory.EisMidHt.ht L a (GlobalTheory.EisMidHt.adVec F y.1) ^ (-s)) < ⊤ := by sorry
