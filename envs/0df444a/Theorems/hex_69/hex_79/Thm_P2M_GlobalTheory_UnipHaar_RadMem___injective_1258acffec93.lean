-- Prove2me | Theorems.hex_69.hex_79.Thm_P2M_GlobalTheory_UnipHaar_RadMem___injective_1258acffec93
-- name    : P2M_GlobalTheory_UnipHaar_RadMem___injective_1258acffec93
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:28:05.200912+00:00
-- url     : https://prove2.me/theorems/69790e90-e4c9-52d9-843b-c2712d13e106
-- title:
--   P2 M Global Theory Unip Haar Rad Mem   injective 1258acffec93: P2 M Global Theory Unip Haar Rad Mem   injective 1258acffec93
-- statement:
--   The P2 M Global Theory Unip Haar Rad Mem   injective 1258acffec93 construction uses the P2 M Global Theory Unip Haar Rad Mem   injective 1258acffec93 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentMemIffWeightRaising.lean#L97-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentMemIffWeightRaising.lean#L97-L102

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Idem3
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompact
import Definitions.hex_7c.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMemIffWeightRaising
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnipHaar GlobalTheory.Mem.UnipCocompact
noncomputable section
open GlobalTheory GlobalTheory.UnipHaar GlobalTheory.UnipHaar.RadMem
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {B : Base F E} {n n₁ : ℕ} {W : Spc F E n} {W₁ : Spc F E n₁} {H : Plane E n n₁} {i₀ i₁ : ℕ}

theorem P2M_GlobalTheory_UnipHaar_RadMem___injective_1258acffec93 (hdet : W₁.J.det ≠ 0) (hA : H.IsAdapted σ B W W₁ i₀ i₁) : Function.Injective H.ι.mulVec := by sorry

alias «GlobalTheory».«UnipHaar».«RadMem».«ι_injective» := P2M_GlobalTheory_UnipHaar_RadMem___injective_1258acffec93
