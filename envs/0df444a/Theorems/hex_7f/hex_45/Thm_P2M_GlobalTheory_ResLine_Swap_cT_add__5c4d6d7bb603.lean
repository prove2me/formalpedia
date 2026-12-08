-- Prove2me | Theorems.hex_7f.hex_45.Thm_P2M_GlobalTheory_ResLine_Swap_cT_add__5c4d6d7bb603
-- name    : P2M_GlobalTheory_ResLine_Swap_cT_add__5c4d6d7bb603
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-08T04:27:13.639609+00:00
-- url     : https://prove2.me/theorems/7f454490-5803-51e6-b6a8-4110823f6a9c
-- title:
--   P2 M Global Theory Res Line Swap c T add  5c4d6d7bb603: P2 M Global Theory Res Line Swap c T add  5c4d6d7bb603
-- statement:
--   The P2 M Global Theory Res Line Swap c T add  5c4d6d7bb603 construction uses the P2 M Global Theory Res Line Swap c T add  5c4d6d7bb603 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoLeAndExistsRatPtsSwap.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoLeAndExistsRatPtsSwap.lean#L17-L19

import Mathlib
import Definitions.hex_a9.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactSpaceAxis
import Definitions.hex_86.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinResidueLine_af037336095268b2
import Definitions.hex_39.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoLeAndExistsRatPtsSwap
import Theorems.hex_3d.hex_1e.Thm_P2M_GlobalTheory_UnitarySplit_cT_add__9947e56985ad

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.StdPar GlobalTheory.ResLine
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ResLine GlobalTheory.ResLine.Swap
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField F] [NumberField E]

theorem P2M_GlobalTheory_ResLine_Swap_cT_add__5c4d6d7bb603 (σ : E →ₐ[F] E) {a b : Type} (M N : Matrix a b E) :
    Formalism.UG.cT (σ : E →+* E) (M + N) = Formalism.UG.cT (σ : E →+* E) M + Formalism.UG.cT (σ : E →+* E) N := by sorry

alias «GlobalTheory».«ResLine».«Swap».«cT_add'» := P2M_GlobalTheory_ResLine_Swap_cT_add__5c4d6d7bb603
