-- Prove2me | Theorems.hex_98.hex_25.Thm_GlobalTheory_LeviRed_rE_mul
-- name    : GlobalTheory.LeviRed.rE_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T06:59:31.550606+00:00
-- url     : https://prove2.me/theorems/9825133b-35ac-552b-8dae-a8fd0ff2a442
-- title:
--   Levi Red: r E mul
-- statement:
--   The Levi Red construction uses the r E mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/LeviRedDef.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/LeviRedDef.lean#L23-L29

import Mathlib
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_4a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusElementActsOnFrameColumns
import Definitions.hex_4d.hex_84.Def_GroundTheory_GlobalFields_Adele_IntegersLattice
import Definitions.hex_dd.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedBasisWittFrame
import Definitions.hex_0f.hex_64.Def_Development_AutomorphicArithmetic_LocalEmbeddings_LeviRedDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct
open GlobalTheory GlobalTheory.LeviRed
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField E]

theorem GlobalTheory.LeviRed.rE_mul (a b : ℝ) : rE F E (a * b) = rE F E a * rE F E b := by sorry
