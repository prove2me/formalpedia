-- Prove2me | Theorems.hex_72.hex_09.Thm_GlobalTheory_TiltAbs_norm_untilt_sub_eq_one_of_pow_fixed
-- name    : GlobalTheory.TiltAbs.norm_untilt_sub_eq_one_of_pow_fixed
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:41:20.562825+00:00
-- url     : https://prove2.me/theorems/72094cd5-9fe5-5b76-967a-99ac4ef611cd
-- title:
--   Tilt Abs: norm untilt sub eq one of pow fixed
-- statement:
--   The Tilt Abs construction uses the norm untilt sub eq one of pow fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormUntiltSubEqOneOfPowFixed.lean#L9-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/NormUntiltSubEqOneOfPowFixed.lean#L9-L37

import Mathlib
import Definitions.hex_d7.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsGauss
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UntiltNormUltrametricEqZero
import Definitions.hex_d8.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUntiltSubEqOneOfPowFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PMon.Gauss
open scoped Formalism.Per
open GlobalTheory GlobalTheory.TiltAbs

theorem GlobalTheory.TiltAbs.norm_untilt_sub_eq_one_of_pow_fixed :
    ∀ (l : ℕ) [Fact l.Prime] (o : ℕ) (ζ ζ' : Formalism.Per.Fl l), 0 < o → ζ ^ (l ^ o) = ζ →
      ζ' ^ (l ^ o) = ζ' → ζ ≠ ζ' → ‖(((ζ - ζ').untilt : Formalism.Per.OC l) : ℂ_[l])‖ = 1 := by sorry
