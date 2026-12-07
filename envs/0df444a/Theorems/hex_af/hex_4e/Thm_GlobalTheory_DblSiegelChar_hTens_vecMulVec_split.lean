-- Prove2me | Theorems.hex_af.hex_4e.Thm_GlobalTheory_DblSiegelChar_hTens_vecMulVec_split
-- name    : GlobalTheory.DblSiegelChar.hTens_vecMulVec_split
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:57:31.701535+00:00
-- url     : https://prove2.me/theorems/af4eb8d3-d217-5280-b67a-7d2be4d18629
-- title:
--   Dbl Siegel Char: h Tens vec Mul Vec split
-- statement:
--   The Dbl Siegel Char construction uses the h Tens vec Mul Vec split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAdaptedProjectionExists.lean#L19-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAdaptedProjectionExists.lean#L19-L29

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_70.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AveragedIntegralFunctional
import Definitions.hex_25.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledDarbouxCoordsCompat
import Definitions.hex_80.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfTraceOrth
import Definitions.hex_77.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedProjectionExists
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
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.DblSiegelChar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.DblSiegelChar.hTens_vecMulVec_split {R A : Type} [CommRing R] [CommRing A] [Algebra R A] (c : A →ₐ[R] A)
    {α β : Type} [Fintype α] [Fintype β] (JA : Matrix α α A) (JB : Matrix β β A) (a a' : α → A) (x x' : β → A) :
    hTens c JA JB (Matrix.vecMulVec a x) (Matrix.vecMulVec a' x') =
      (∑ i, ∑ k, a i * JA i k * c (a' k)) * ∑ j, ∑ l, x j * JB j l * c (x' l) := by sorry
