-- Prove2me | Theorems.hex_8d.hex_48.Thm_GlobalTheory_PowerSumDiv_one_le_absNorm
-- name    : GlobalTheory.PowerSumDiv.one_le_absNorm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:52:35.035153+00:00
-- url     : https://prove2.me/theorems/8d48cfd4-6c56-5308-99c8-3a715acfe761
-- title:
--   Power Sum Div: one le abs Norm
-- statement:
--   The Power Sum Div construction uses the one le abs Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsOneLeNormPsumMultiset.lean#L99-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsOneLeNormPsumMultiset.lean#L99-L102

import Mathlib
import Definitions.hex_ee.hex_fa.Def_ReciprocityTheory_NeutralLocalFields_LocalFieldComparison_TendstoPrimeIdealZetaSumUniv
import Definitions.hex_60.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsOneLeNormPsumMultiset
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset MvPolynomial
open NumberField IsDedekindDomain Filter Topology
open GlobalTheory GlobalTheory.PowerSumDiv

theorem GlobalTheory.PowerSumDiv.one_le_absNorm {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) :
    (1 : ℝ) ≤ (Ideal.absNorm w.asIdeal : ℝ) := by sorry
