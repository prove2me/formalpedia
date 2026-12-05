-- Prove2me | Theorems.hex_c9.hex_a3.Thm_GlobalTheory_T_bounded_adeles_subring
-- name    : GlobalTheory.T.bounded_adeles_subring
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:25:10.679485+00:00
-- url     : https://prove2.me/theorems/c9a3760e-d3f9-5983-937f-46f3676d3d85
-- title:
--   T: bounded adeles subring
-- statement:
--   The T construction uses the bounded adeles subring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedAdelesSubringStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedAdelesSubringStatement.lean#L9-L10

import Mathlib
import Definitions.hex_e7.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedAdelesSubring
import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedAdelesSubringStatement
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.bounded_adeles_subring : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (ι : Type), ∃ R : Subring (ι → AE F E), (R : Set (ι → AE F E)) = Bdd F E ι := by sorry
