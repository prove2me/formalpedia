-- Prove2me | Theorems.hex_9e.hex_dc.Thm_GlobalTheory_ConjComb_sq_sum_le
-- name    : GlobalTheory.ConjComb.sq_sum_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T01:19:04.028159+00:00
-- url     : https://prove2.me/theorems/9edc8bc9-645a-582f-b2fb-631068e614df
-- title:
--   Conj Comb: sq sum le
-- statement:
--   The Conj Comb construction uses the sq sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjTorsionTranslateCombinationEntireGaussianGro.lean#L22-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjTorsionTranslateCombinationEntireGaussianGro.lean#L22-L32

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_06.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjTorsionTranslateVacuumEntireGaussianGrowthStatement
import Definitions.hex_b2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTraceCompatibleTorusEmbeddingStandardTorus
import Definitions.hex_1a.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjTorsionTranslateCombinationEntireGaussianGro
import Theorems.hex_68.hex_d3.Thm_Formalism_L2_Geo_ExtensionFiltration_sq_sum_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ConjComb

theorem GlobalTheory.ConjComb.sq_sum_le {k : ℕ} (c f : Fin k → ℂ) (n B : ℝ) (hB : 0 ≤ B) (hc : ∑ i, ‖c i‖ ≤ n) (hf : ∀ i, ‖f i‖ ^ 2 ≤ B) :
    ‖∑ i, c i * f i‖ ^ 2 ≤ n ^ 2 * B := by sorry
