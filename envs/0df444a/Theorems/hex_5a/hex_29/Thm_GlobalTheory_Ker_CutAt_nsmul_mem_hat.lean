-- Prove2me | Theorems.hex_5a.hex_29.Thm_GlobalTheory_Ker_CutAt_nsmul_mem_hat
-- name    : GlobalTheory.Ker.CutAt.nsmul_mem_hat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:17:07.71151+00:00
-- url     : https://prove2.me/theorems/5a29af60-b152-5c8e-a560-47347c9847ab
-- title:
--   Cut At: nsmul mem hat
-- statement:
--   The Cut At construction uses the nsmul mem hat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsRationalRealTrivialAtCongruentFactor.lean#L25-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsRationalRealTrivialAtCongruentFactor.lean#L25-L37

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_77.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IdempotentAdelesAndSmallAdelicMatrices
import Definitions.hex_bf.hex_21.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUnitaryAdelicDecompositionSplitSupport
import Definitions.hex_25.hex_37.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsRepSuppSplit
import Definitions.hex_b9.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsRationalRealTrivialAtCongruentFactor
import Theorems.hex_98.hex_d7.Thm_GlobalTheory_AdLat_Translate_nsmul_mem_hat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.CutAt
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.UnRep GlobalTheory.UnRep.SplitRep
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
omit [NumberField E]

theorem GlobalTheory.Ker.CutAt.nsmul_mem_hat (L : Submodule (𝓞 E) (Fin n → E)) (M : ℕ) (J : Ideal (𝓞 E)) (hM : (M : 𝓞 E) ∈ J)
    {z : Fin n → RA F E} (hz : z ∈ hat F (L : Set (Fin n → E))) :
    M • z ∈ hat F ((J • L : Submodule (𝓞 E) (Fin n → E)) : Set (Fin n → E)) := by sorry
