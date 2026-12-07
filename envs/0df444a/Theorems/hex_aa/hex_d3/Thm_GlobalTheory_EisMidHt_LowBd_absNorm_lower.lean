-- Prove2me | Theorems.hex_aa.hex_d3.Thm_GlobalTheory_EisMidHt_LowBd_absNorm_lower
-- name    : GlobalTheory.EisMidHt.LowBd.absNorm_lower
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:08:22.209985+00:00
-- url     : https://prove2.me/theorems/aad331ff-facf-56f1-9eaa-26d940ff460a
-- title:
--   Low Bd: abs Norm lower
-- statement:
--   The Low Bd construction uses the abs Norm lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeHeightUniformLowerBound.lean#L129-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeHeightUniformLowerBound.lean#L129-L154

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_d8.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeVectorContentIdealNormProductStatement
import Definitions.hex_ce.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeHeightUniformLowerBound
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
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
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.EisMidHt GlobalTheory.EisMidHt.LowBd
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}

theorem GlobalTheory.EisMidHt.LowBd.absNorm_lower {L : Submodule (𝓞 E) (Fin n → E)} {d : 𝓞 E}
    (hd : ∀ l ∈ L, ∀ i, ∃ z : 𝓞 E, algebraMap (𝓞 E) E z = (d : E) * l i) (hd0 : d ≠ 0)
    {y : Fin n → E} {i : Fin n} (hi : y i ≠ 0) {I : FractionalIdeal (nonZeroDivisors (𝓞 E)) E} (hI0 : I ≠ 0)
    (hI : ∀ c : E, c ∈ I ↔ c • y ∈ L) :
    1 ≤ |((Algebra.norm ℚ (d : E) : ℚ) : ℝ)| * |((Algebra.norm ℚ (y i) : ℚ) : ℝ)| * (FractionalIdeal.absNorm I : ℝ) := by sorry
