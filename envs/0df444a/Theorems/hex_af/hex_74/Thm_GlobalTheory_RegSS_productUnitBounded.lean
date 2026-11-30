-- Prove2me | Theorems.hex_af.hex_74.Thm_GlobalTheory_RegSS_productUnitBounded
-- name    : GlobalTheory.RegSS.productUnitBounded
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T07:04:22.866833+00:00
-- url     : https://prove2.me/theorems/af74ea1c-e17a-5270-93d9-0a84861aa6f3
-- title:
--   Reg SS: product Unit Bounded
-- statement:
--   The Reg SS construction uses the product Unit Bounded property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdelicUnitTranslateBoundedOfFactors.lean#L60-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AdelicUnitTranslateBoundedOfFactors.lean#L60-L111

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_b0.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdelicUnitTranslateBoundedOfFactors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG NumberField GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.RegSS

theorem GlobalTheory.RegSS.productUnitBounded (hL : TensorLattice) : ProductUnitBounded := by sorry
