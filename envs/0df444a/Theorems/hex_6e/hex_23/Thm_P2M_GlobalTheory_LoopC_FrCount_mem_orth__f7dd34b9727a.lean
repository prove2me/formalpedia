-- Prove2me | Theorems.hex_6e.hex_23.Thm_P2M_GlobalTheory_LoopC_FrCount_mem_orth__f7dd34b9727a
-- name    : P2M_GlobalTheory_LoopC_FrCount_mem_orth__f7dd34b9727a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:45:26.141573+00:00
-- url     : https://prove2.me/theorems/6e23665b-431b-5d2f-8fe5-81922ee6daf4
-- title:
--   P2 M Global Theory Loop C Fr Count mem orth  f7dd34b9727a: P2 M Global Theory Loop C Fr Count mem orth  f7dd34b9727a
-- statement:
--   The P2 M Global Theory Loop C Fr Count mem orth  f7dd34b9727a construction uses the P2 M Global Theory Loop C Fr Count mem orth  f7dd34b9727a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameTermCountSublatticeBound.lean#L87-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FrameTermCountSublatticeBound.lean#L87-L88

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_7d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EncardBiUnionLe
import Definitions.hex_05.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardExactGramIntegralFrameClassesLeStatement
import Definitions.hex_df.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsExactGramFrameInTermClassStatement
import Definitions.hex_17.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFrameFixingIsometrySplitRowLatticeStatement
import Definitions.hex_d0.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameTermCountSublatticeBound
import Theorems.hex_42.hex_f8.Thm_Formalism_ThetaLiftIndependence_FiniteFieldPlancherel_orth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.FrCount
open GlobalTheory.LoopC.FrEqv
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}

theorem P2M_GlobalTheory_LoopC_FrCount_mem_orth__f7dd34b9727a {U : Submodule E S.V} {y : S.V} : y ∈ orth S U ↔ ∀ x ∈ U, S.hT x y = 0 := by sorry

alias «GlobalTheory».«LoopC».«FrCount».«mem_orth'» := P2M_GlobalTheory_LoopC_FrCount_mem_orth__f7dd34b9727a
