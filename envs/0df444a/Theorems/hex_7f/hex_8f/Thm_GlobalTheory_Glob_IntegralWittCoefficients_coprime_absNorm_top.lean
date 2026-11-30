-- Prove2me | Theorems.hex_7f.hex_8f.Thm_GlobalTheory_Glob_IntegralWittCoefficients_coprime_absNorm_top
-- name    : GlobalTheory.Glob.IntegralWittCoefficients.coprime_absNorm_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T13:41:20.992449+00:00
-- url     : https://prove2.me/theorems/7f8f34d5-a2fe-5654-9214-9838add945d9
-- title:
--   Integral Witt Coefficients: coprime abs Norm top
-- statement:
--   The Integral Witt Coefficients construction uses the coprime abs Norm top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDiscriminantTwelfthRootOfIdeal.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsDiscriminantTwelfthRootOfIdeal.lean#L32-L33

import Mathlib
import Definitions.hex_19.hex_65.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LatticeIntegralCoordinates
import Definitions.hex_37.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixedOfContract
import Definitions.hex_20.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DatumCurveIntegralUnitDiscModel
import Definitions.hex_83.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDiscriminantTwelfthRootOfIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric
open GlobalTheory GlobalTheory.Glob GlobalTheory.Glob.IntegralWittCoefficients

theorem GlobalTheory.Glob.IntegralWittCoefficients.coprime_absNorm_top (D : D7) (p : ℕ) :
    Nat.Coprime (Ideal.absNorm (⊤ : Ideal (𝓞 D.host.K))) p := by sorry
