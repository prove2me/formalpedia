-- Prove2me | Theorems.hex_4a.hex_aa.Thm_GlobalTheory_dualTens_casimir_apply
-- name    : GlobalTheory.dualTens_casimir_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:38:09.01025+00:00
-- url     : https://prove2.me/theorems/4aaa1ea0-ffa4-5bd5-8ead-9f459733fa5c
-- title:
--   Global Theory: dual Tens casimir apply
-- statement:
--   The Global Theory construction uses the dual Tens casimir apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SplitCasimirEigenvalueOnDualTensorSummand.lean#L12-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SplitCasimirEigenvalueOnDualTensorSummand.lean#L12-L31

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_15.hex_b7.Def_Formalism_RealPlaceAnalysis_StatementKT
import Definitions.hex_48.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SplitCasimirEigenvalueOnDualTensorSummand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
open GlobalTheory

theorem GlobalTheory.dualTens_casimir_apply {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {n : ℕ}
    (E : Fin n → Fin n → Module.End ℂ M) (x : Fin n → M) (i : Fin n) :
    ∑ a, ∑ b, dualTens E a b (dualTens E b a x) i
      = Formalism.REAL.Cas E (x i) + (2 : ℂ) • splitCas E x i + (n : ℂ) • x i := by sorry
