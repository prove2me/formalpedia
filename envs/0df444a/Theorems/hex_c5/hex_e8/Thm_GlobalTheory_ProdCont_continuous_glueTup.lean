-- Prove2me | Theorems.hex_c5.hex_e8.Thm_GlobalTheory_ProdCont_continuous_glueTup
-- name    : GlobalTheory.ProdCont.continuous_glueTup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:24:11.970643+00:00
-- url     : https://prove2.me/theorems/c5e8014b-d7df-5a89-b515-e5fb765a0788
-- title:
--   Prod Cont: continuous glue Tup
-- statement:
--   The Prod Cont construction uses the continuous glue Tup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ContinuousHasCompactSupportInfFinProductTestFunc.lean#L18-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ContinuousHasCompactSupportInfFinProductTestFunc.lean#L18-L38

import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_0f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableEmbeddingAdelicTupleLocalComponents
import Definitions.hex_e4.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousHasCompactSupportInfFinProductTestFunc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.ProdCont
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {d : ℕ} (b : Module.Basis (Fin d) F E) {M n : ℕ}

theorem GlobalTheory.ProdCont.continuous_glueTup : Continuous (glueTup (F := F) (E := E) b (M := M) (n := n)) := by sorry
