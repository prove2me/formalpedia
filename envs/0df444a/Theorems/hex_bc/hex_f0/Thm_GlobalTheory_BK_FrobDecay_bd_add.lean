-- Prove2me | Theorems.hex_bc.hex_f0.Thm_GlobalTheory_BK_FrobDecay_bd_add
-- name    : GlobalTheory.BK.FrobDecay.bd_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T13:24:21.630806+00:00
-- url     : https://prove2.me/theorems/bcf0363d-576c-5501-ae27-5e8314c17847
-- title:
--   Frob Decay: bd add
-- statement:
--   The Frob Decay construction uses the bd add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusRecursionDifferencesDecayGaussNorm.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusRecursionDifferencesDecayGaussNorm.lean#L17-L20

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

theorem GlobalTheory.BK.FrobDecay.bd_add {ρ b : ℝ} {f g : K⟦X⟧} (hρ : 0 ≤ ρ) (hf : CoeffBd ρ b f) (hg : CoeffBd ρ b g) :
    CoeffBd ρ b (f + g) := by sorry
