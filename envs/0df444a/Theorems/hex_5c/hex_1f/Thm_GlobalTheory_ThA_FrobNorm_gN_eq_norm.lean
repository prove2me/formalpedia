-- Prove2me | Theorems.hex_5c.hex_1f.Thm_GlobalTheory_ThA_FrobNorm_gN_eq_norm
-- name    : GlobalTheory.ThA.FrobNorm.gN_eq_norm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:57:34.779007+00:00
-- url     : https://prove2.me/theorems/5c1f49a2-9e77-5bc8-8386-a450a24a35c1
-- title:
--   Frob Norm: g N eq norm
-- statement:
--   The Frob Norm construction uses the g N eq norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumNormSqEqTrace.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumNormSqEqTrace.lean#L35-L39

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_34.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumNormSqEqTrace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.FrobNorm
variable {k r : ℕ}
open scoped Matrix.Norms.Frobenius

theorem GlobalTheory.ThA.FrobNorm.gN_eq_norm (g : B.Mat k r) : B.gN g = ‖g‖ := by sorry
