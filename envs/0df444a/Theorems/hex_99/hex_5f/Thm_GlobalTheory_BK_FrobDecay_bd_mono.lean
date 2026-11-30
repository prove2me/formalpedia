-- Prove2me | Theorems.hex_99.hex_5f.Thm_GlobalTheory_BK_FrobDecay_bd_mono
-- name    : GlobalTheory.BK.FrobDecay.bd_mono
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T13:05:27.043908+00:00
-- url     : https://prove2.me/theorems/995fa483-358d-5ffa-8f7b-2be2f3f97ccb
-- title:
--   Frob Decay: bd mono
-- statement:
--   The Frob Decay construction uses the bd mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusRecursionDifferencesDecayGaussNorm.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusRecursionDifferencesDecayGaussNorm.lean#L37-L39

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_49.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusRecursionDifferencesDecayGaussNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK Filter Topology
open GlobalTheory GlobalTheory.BK GlobalTheory.BK.FrobDecay
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem GlobalTheory.BK.FrobDecay.bd_mono {ρ ρ' b : ℝ} {f : K⟦X⟧} (hρ : 0 ≤ ρ') (h : ρ' ≤ ρ) (hf : CoeffBd ρ b f) :
    CoeffBd ρ' b f := by sorry
