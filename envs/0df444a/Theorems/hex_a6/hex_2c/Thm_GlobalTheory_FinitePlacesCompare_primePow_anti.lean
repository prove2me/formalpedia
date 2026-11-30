-- Prove2me | Theorems.hex_a6.hex_2c.Thm_GlobalTheory_FinitePlacesCompare_primePow_anti
-- name    : GlobalTheory.FinitePlacesCompare.primePow_anti
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:16:20.313288+00:00
-- url     : https://prove2.me/theorems/a62c9cee-6f13-5ee6-9a31-15a161c6a1c3
-- title:
--   Finite Places Compare: prime Pow anti
-- statement:
--   The Finite Places Compare construction uses the prime Pow anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FpTiedIffExistsLeafFP.lean#L25-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FpTiedIffExistsLeafFP.lean#L25-L35

import Mathlib
import Definitions.hex_41.hex_e5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_FunctionalLowerBoundOfConditionsNumeric
import Definitions.hex_7e.hex_c1.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledValuationFormula
import Definitions.hex_16.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FpTiedIffExistsLeafFP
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

theorem GlobalTheory.FinitePlacesCompare.primePow_anti (w : HeightOneSpectrum (𝓞 K)) {n n' : ℤ} (h : n' ≤ n) : primePow w n ≤ primePow w n' := by sorry
