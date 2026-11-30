-- Prove2me | Theorems.hex_9f.hex_fc.Thm_P2M_GlobalTheory_Amp_YBound_prod_le_pow__29bdd4a3c0ef
-- name    : P2M_GlobalTheory_Amp_YBound_prod_le_pow__29bdd4a3c0ef
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:05:11.473775+00:00
-- url     : https://prove2.me/theorems/9ffc2fe8-5b7f-5e51-bc49-d5d876dca2c6
-- title:
--   P2 M Global Theory Amp YBound prod le pow  29bdd4a3c0ef: P2 M Global Theory Amp YBound prod le pow  29bdd4a3c0ef
-- statement:
--   The P2 M Global Theory Amp YBound prod le pow  29bdd4a3c0ef construction uses the P2 M Global Theory Amp YBound prod le pow  29bdd4a3c0ef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TopMinorAndGramNumberLeMajorantLengths.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TopMinorAndGramNumberLeMajorantLengths.lean#L41-L44

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_2e.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MajorantFlagLengthsInvarianceTorusPositivity
import Definitions.hex_bf.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramSchmidtLengths
import Definitions.hex_fa.hex_2e.Def_Formalism_FlagUnipotentLattices_CardSubgroupsOfIndexLe
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_5b.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TopMinorAndGramNumberLeMajorantLengths
import Theorems.hex_d0.hex_bf.Thm_GlobalTheory_Amp_GramFlag_eucl_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.YBound
open GlobalTheory.Amp.GramFlag (eucl_eq)

theorem P2M_GlobalTheory_Amp_YBound_prod_le_pow__29bdd4a3c0ef {n : ℕ} (f : Fin n → ℝ) (R : ℝ) (h0 : ∀ i, 0 ≤ f i) (h : ∀ i, f i ≤ R) :
    ∏ i, f i ≤ R ^ n := by sorry

alias «GlobalTheory».«Amp».«YBound».«prod_le_pow'» := P2M_GlobalTheory_Amp_YBound_prod_le_pow__29bdd4a3c0ef
