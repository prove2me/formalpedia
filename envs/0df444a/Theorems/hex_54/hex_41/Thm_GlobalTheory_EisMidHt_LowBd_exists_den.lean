-- Prove2me | Theorems.hex_54.hex_41.Thm_GlobalTheory_EisMidHt_LowBd_exists_den
-- name    : GlobalTheory.EisMidHt.LowBd.exists_den
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:07:57.622676+00:00
-- url     : https://prove2.me/theorems/544138e5-9214-5957-9dc3-e029649ef376
-- title:
--   Low Bd: exists den
-- statement:
--   The Low Bd construction uses the exists den property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeHeightUniformLowerBound.lean#L104-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeHeightUniformLowerBound.lean#L104-L127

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
import Theorems.hex_bf.hex_f5.Thm_Formalism_L2_Pj_DatLin_exists_den
import Theorems.hex_ea.hex_b4.Thm_GlobalTheory_AdelicU_SelfDual_exists_den
import Theorems.hex_90.hex_ee.Thm_GlobalTheory_GridWeil_exists_den
import Theorems.hex_29.hex_81.Thm_GlobalTheory_HermDen_exists_den
import Theorems.hex_24.hex_a2.Thm_ReciprocityTheory_Gal_exists_den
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

theorem GlobalTheory.EisMidHt.LowBd.exists_den (L : Submodule (𝓞 E) (Fin n → E)) (hL : L.FG) :
    ∃ d : 𝓞 E, d ≠ 0 ∧ ∀ l ∈ L, ∀ i, ∃ z : 𝓞 E, algebraMap (𝓞 E) E z = (d : E) * l i := by sorry
