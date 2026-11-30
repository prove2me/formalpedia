-- Prove2me | Theorems.hex_6f.hex_1e.Thm_GlobalTheory_Count_Test_embedding_cases
-- name    : GlobalTheory.Count.Test.embedding_cases
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T05:01:10.138048+00:00
-- url     : https://prove2.me/theorems/6f1ec039-dce5-4183-807e-2d6bc7d0eb3a
-- title:
--   Test: embedding cases
-- statement:
--   The Test construction uses the embedding cases property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/LamXEquivariant.lean#L96-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/LamXEquivariant.lean#L96-L154

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_db.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LamXEquivariant
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.Count GlobalTheory.Count.Test
open Formalism.MainNotions.S GlobalTheory.Count
variable (I : AutInst)

theorem GlobalTheory.Count.Test.embedding_cases (w : InfinitePlace I.E) :
    w.embedding = I.φ (w.comap (algebraMap I.F I.E)) ∨
      w.embedding = ComplexEmbedding.conjugate (I.φ (w.comap (algebraMap I.F I.E))) := by sorry
