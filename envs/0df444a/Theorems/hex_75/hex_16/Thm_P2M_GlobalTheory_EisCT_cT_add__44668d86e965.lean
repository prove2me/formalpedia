-- Prove2me | Theorems.hex_75.hex_16.Thm_P2M_GlobalTheory_EisCT_cT_add__44668d86e965
-- name    : P2M_GlobalTheory_EisCT_cT_add__44668d86e965
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:17:17.212031+00:00
-- url     : https://prove2.me/theorems/7516df07-7e73-55ab-afd3-ffa420aff267
-- title:
--   P2 M Global Theory Eis CT c T add  44668d86e965: P2 M Global Theory Eis CT c T add  44668d86e965
-- statement:
--   The P2 M Global Theory Eis CT c T add  44668d86e965 construction uses the P2 M Global Theory Eis CT c T add  44668d86e965 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRationalPointSwappingFirstColumns.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRationalPointSwappingFirstColumns.lean#L28-L30

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_0b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalPointSwappingFirstColumns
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
open GlobalTheory GlobalTheory.EisCT
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField F] [NumberField E]

theorem P2M_GlobalTheory_EisCT_cT_add__44668d86e965 (σ : E →ₐ[F] E) {a b : Type} (M N : Matrix a b E) :
    Formalism.UG.cT (σ : E →+* E) (M + N) = Formalism.UG.cT (σ : E →+* E) M + Formalism.UG.cT (σ : E →+* E) N := by sorry

alias «GlobalTheory».«EisCT».«cT_add'» := P2M_GlobalTheory_EisCT_cT_add__44668d86e965
