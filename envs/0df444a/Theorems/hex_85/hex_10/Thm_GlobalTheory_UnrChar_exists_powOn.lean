-- Prove2me | Theorems.hex_85.hex_10.Thm_GlobalTheory_UnrChar_exists_powOn
-- name    : GlobalTheory.UnrChar.exists_powOn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T09:40:59.845508+00:00
-- url     : https://prove2.me/theorems/85101199-7d55-5188-9cc4-1141a63b7380
-- title:
--   Unr Char: exists pow On
-- statement:
--   The Unr Char construction uses the exists pow On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedPadicDecompositionHomExists.lean#L95-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedPadicDecompositionHomExists.lean#L95-L127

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
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]
variable [NumberField F] [IsAlgClosure F Ω]

theorem GlobalTheory.UnrChar.exists_powOn {p : ℕ} [Fact p.Prime] (A : ValuationSubring Ω) (hp : A.valuation (p : Ω) < 1)
    (g : A.decompositionSubgroup F) (n : ℕ) : ∃ e, PowOn p (g : Ω ≃ₐ[F] Ω) n e := by sorry
