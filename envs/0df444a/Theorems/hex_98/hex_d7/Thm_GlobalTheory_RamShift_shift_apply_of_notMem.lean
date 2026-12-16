-- Prove2me | Theorems.hex_98.hex_d7.Thm_GlobalTheory_RamShift_shift_apply_of_notMem
-- name    : GlobalTheory.RamShift.shift_apply_of_notMem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:59:59.90322+00:00
-- url     : https://prove2.me/theorems/98d78e87-e9c5-5a13-8b01-4f21958ea962
-- title:
--   Ram Shift: shift apply of not Mem
-- statement:
--   The Ram Shift construction uses the shift apply of not Mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CondExpEqZeroOfNotMem.lean#L68-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CondExpEqZeroOfNotMem.lean#L68-L72

import Mathlib
import Definitions.hex_ec.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocFacOfNeg
import Definitions.hex_a4.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PsiLocConductorEventually
import Definitions.hex_df.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnipMulMemCell
import Definitions.hex_1a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CondExpEqZeroOfNotMem
import Theorems.hex_a9.hex_90.Thm_GlobalTheory_IsGradedMap_shift
import Theorems.hex_b2.hex_71.Thm_GlobalTheory_IsHilbertPoly_shift
import Theorems.hex_d8.hex_93.Thm_GlobalTheory_LGrp_IsRatIn_shift

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.UG
open GlobalTheory GlobalTheory.RamShift
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.RamShift.shift_apply_of_notMem (m : ℕ) {T : Finset (HeightOneSpectrum (𝓞 E))}
    (ϖ : ∀ w : HeightOneSpectrum (𝓞 E), (w.adicCompletion E)ˣ) {w : HeightOneSpectrum (𝓞 E)} (hw : w ∉ T) :
    (shift m T ϖ).1 w = fun i : Fin (m + 1) => condExp ϖ w * ((m : ℤ) - ((i : ℕ) : ℤ)) := by sorry
