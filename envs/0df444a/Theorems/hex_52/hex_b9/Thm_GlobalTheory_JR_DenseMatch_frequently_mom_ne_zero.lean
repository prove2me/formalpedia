-- Prove2me | Theorems.hex_52.hex_b9.Thm_GlobalTheory_JR_DenseMatch_frequently_mom_ne_zero
-- name    : GlobalTheory.JR.DenseMatch.frequently_mom_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T13:10:16.755617+00:00
-- url     : https://prove2.me/theorems/52b986c8-c05e-5c9e-8e57-349db35888f9
-- title:
--   Dense Match: frequently mom ne zero
-- statement:
--   The Dense Match construction uses the frequently mom ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JacquetRallisMatchOfDenseSeparable.lean#L139-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JacquetRallisMatchOfDenseSeparable.lean#L139-L149

import Mathlib
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_0d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantImageOpenClosedLocalSectionsStatement
import Definitions.hex_42.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisOrbitalIntegralsInvariantLocallyConStatement
import Definitions.hex_81.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetRallisMatchOfDenseSeparable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.JR Matrix MeasureTheory Filter Topology Polynomial
open GlobalTheory GlobalTheory.JR GlobalTheory.JR.DenseMatch

theorem GlobalTheory.JR.DenseMatch.frequently_mom_ne_zero {F : Type} [NontriviallyNormedField F] (s : ℕ) (a₀ : Inv (s + 1) F) :
    ∃ᶠ a in 𝓝 a₀, mom (sec a) 0 ≠ 0 := by sorry
