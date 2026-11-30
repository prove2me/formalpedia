-- Prove2me | Theorems.hex_a3.hex_9b.Thm_GlobalTheory_FinitePlacesCompare_lw_nonneg
-- name    : GlobalTheory.FinitePlacesCompare.lw_nonneg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:16:18.506333+00:00
-- url     : https://prove2.me/theorems/a39bda3e-d25a-5bd0-9786-02f150f29d5e
-- title:
--   Finite Places Compare: lw nonneg
-- statement:
--   The Finite Places Compare construction uses the lw nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FpTiedIffExistsLeafFP.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FpTiedIffExistsLeafFP.lean#L16-L17

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_7e.hex_c1.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledValuationFormula
import Definitions.hex_16.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FpTiedIffExistsLeafFP
import Theorems.hex_f4.hex_8e.Thm_Formalism_PairingDivisionLocalBalance_lw_nonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.FinitePlacesCompare
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.Indef.Tree GlobalTheory.IndefiniteRowSideFullHecke.ScaledValuationFormula
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.FinitePlacesCompare.lw_nonneg (w : HeightOneSpectrum (𝓞 K)) : 0 ≤ lw w := by sorry
