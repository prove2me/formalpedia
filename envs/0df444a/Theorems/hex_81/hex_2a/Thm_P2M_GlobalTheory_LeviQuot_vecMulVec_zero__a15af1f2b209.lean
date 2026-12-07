-- Prove2me | Theorems.hex_81.hex_2a.Thm_P2M_GlobalTheory_LeviQuot_vecMulVec_zero__a15af1f2b209
-- name    : P2M_GlobalTheory_LeviQuot_vecMulVec_zero__a15af1f2b209
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T15:06:07.131838+00:00
-- url     : https://prove2.me/theorems/812ae1c2-c867-50af-8472-b59c6c838b62
-- title:
--   P2 M Global Theory Levi Quot vec Mul Vec zero  a15af1f2b209: P2 M Global Theory Levi Quot vec Mul Vec zero  a15af1f2b209
-- statement:
--   The P2 M Global Theory Levi Quot vec Mul Vec zero  a15af1f2b209 construction uses the P2 M Global Theory Levi Quot vec Mul Vec zero  a15af1f2b209 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeATripleStabilizer.lean#L155-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawTypeATripleStabilizer.lean#L155-L156

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_4f.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeFinIntEq
import Definitions.hex_42.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawTypeATripleStabilizer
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
open GlobalTheory GlobalTheory.LeviQuot
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] (σ : E →ₐ[F] E)
variable {n b : ℕ}

theorem P2M_GlobalTheory_LeviQuot_vecMulVec_zero__a15af1f2b209 {R : Type} [MulZeroClass R] {m p : Type} (w : m → R) : vecMulVec w (0 : p → R) = 0 := by sorry

alias «GlobalTheory».«LeviQuot».«vecMulVec_zero'» := P2M_GlobalTheory_LeviQuot_vecMulVec_zero__a15af1f2b209
