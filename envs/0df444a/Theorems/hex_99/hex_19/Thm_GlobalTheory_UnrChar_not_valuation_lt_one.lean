-- Prove2me | Theorems.hex_99.hex_19.Thm_GlobalTheory_UnrChar_not_valuation_lt_one
-- name    : GlobalTheory.UnrChar.not_valuation_lt_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:24:37.686917+00:00
-- url     : https://prove2.me/theorems/99198511-c573-59e8-9735-d959ff32b9b4
-- title:
--   Unr Char: not valuation lt one
-- statement:
--   The Unr Char construction uses the not valuation lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedPadicDecompositionHomExists.lean#L49-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedPadicDecompositionHomExists.lean#L49-L58

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_1c.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusAndExponentModEq
import Definitions.hex_dc.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RingHomApplyEqPowOfPowPowEqSelfStatement
import Definitions.hex_d4.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPadicIntOfCompatibleZmodPowStatement
import Definitions.hex_35.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicIntContinuousHomNormalizeOneStatement
import Definitions.hex_2e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobAtPlaceOverPrimeStatement
import Definitions.hex_4b.hex_81.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedPadicDecompositionHomExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.Gal Pointwise
open GlobalTheory GlobalTheory.UnrChar

theorem GlobalTheory.UnrChar.not_valuation_lt_one {Ω : Type} [Field Ω] {p : ℕ} [Fact p.Prime] (A : ValuationSubring Ω)
    (hp : A.valuation (p : Ω) < 1) (n : ℕ) : ¬ A.valuation ((p ^ p ^ n - 1 : ℕ) : Ω) < 1 := by sorry
