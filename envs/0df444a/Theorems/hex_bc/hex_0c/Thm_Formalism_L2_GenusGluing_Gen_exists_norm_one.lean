-- Prove2me | Theorems.hex_bc.hex_0c.Thm_Formalism_L2_GenusGluing_Gen_exists_norm_one
-- name    : Formalism.L2.GenusGluing.Gen.exists_norm_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T07:07:43.936465+00:00
-- url     : https://prove2.me/theorems/bc0c6afb-0666-5c55-a5c6-98e708cd12db
-- title:
--   Gen: exists norm one
-- statement:
--   The Gen construction uses the exists norm one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/GenusApproximationProofs/EvaluationNeZeroHolds.lean#L94-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GenusGluing/GenusApproximation/GenusApproximationProofs/EvaluationNeZeroHolds.lean#L94-L124

import Definitions.hex_68.hex_ad.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_FactsW
import Definitions.hex_36.hex_e8.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_IdempotentCalculationHolds
import Definitions.hex_b6.hex_3f.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_GlueSmulSame
import Definitions.hex_df.hex_5b.Def_Formalism_LocalToGlobal_GenusGluing_GenusApproximation_GenusApproximationProofs_EvaluationNeZeroHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GenusGluing Formalism.L2.GenusGluing.Gen
open NumberField IsDedekindDomain Matrix Formalism.L2.Col
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]

theorem Formalism.L2.GenusGluing.Gen.exists_norm_one (hc : Formalism.BasicNotions.CMData F E) : ∃ t : E, star t * t = 1 ∧ star t - t ≠ 0 := by sorry
