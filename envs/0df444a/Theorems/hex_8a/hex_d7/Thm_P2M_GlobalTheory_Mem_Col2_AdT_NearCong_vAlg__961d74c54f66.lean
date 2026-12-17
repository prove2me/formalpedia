-- Prove2me | Theorems.hex_8a.hex_d7.Thm_P2M_GlobalTheory_Mem_Col2_AdT_NearCong_vAlg__961d74c54f66
-- name    : P2M_GlobalTheory_Mem_Col2_AdT_NearCong_vAlg__961d74c54f66
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:09:28.151871+00:00
-- url     : https://prove2.me/theorems/8ad7288b-737f-564d-a096-683e053feaa9
-- title:
--   P2 M Global Theory Mem Col2 Ad T Near Cong v Alg  961d74c54f66: P2 M Global Theory Mem Col2 Ad T Near Cong v Alg  961d74c54f66
-- statement:
--   The P2 M Global Theory Mem Col2 Ad T Near Cong v Alg  961d74c54f66 construction uses the P2 M Global Theory Mem Col2 Ad T Near Cong v Alg  961d74c54f66 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RationalAutomorphismCongruentNearFrameReading.lean#L77-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RationalAutomorphismCongruentNearFrameReading.lean#L77-L79

import Mathlib
import Definitions.hex_5f.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsInvOne
import Definitions.hex_7f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicMatrixCongruenceBadPrimeIffCompletionStatement
import Definitions.hex_d5.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrFrobeniusLift
import Definitions.hex_75.hex_65.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaQuotientCharMulInvEqOne
import Definitions.hex_5d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RationalAutomorphismCongruentNearFrameReading
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.AdT Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.AdT GlobalTheory.Mem.Col2.AdT.NearCong
open WithZero
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}

theorem P2M_GlobalTheory_Mem_Col2_AdT_NearCong_vAlg__961d74c54f66 (P : HeightOneSpectrum (𝓞 E)) (x : E) :
    Valued.v (algebraMap E (P.adicCompletion E) x) = P.valuation E x := by sorry

alias «GlobalTheory».«Mem».«Col2».«AdT».«NearCong».«vAlg'» := P2M_GlobalTheory_Mem_Col2_AdT_NearCong_vAlg__961d74c54f66
