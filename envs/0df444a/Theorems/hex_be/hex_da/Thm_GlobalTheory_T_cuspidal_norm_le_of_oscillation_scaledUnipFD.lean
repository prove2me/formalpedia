-- Prove2me | Theorems.hex_be.hex_da.Thm_GlobalTheory_T_cuspidal_norm_le_of_oscillation_scaledUnipFD
-- name    : GlobalTheory.T.cuspidal_norm_le_of_oscillation_scaledUnipFD
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:42:16.73453+00:00
-- url     : https://prove2.me/theorems/bedad533-5937-5a0e-b900-9608176fe100
-- title:
--   T: cuspidal norm le of oscillation scaled Unip FD
-- statement:
--   The T construction uses the cuspidal norm le of oscillation scaled Unip FD property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalNormLeOfOscillationScaledUnipFDStatement.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalNormLeOfOscillationScaledUnipFDStatement.lean#L10-L14

import Mathlib
import Definitions.hex_99.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalNormLeOfOscillationScaledUnipFD
import Mathlib
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
import Definitions.hex_75.hex_0d.Def_GroundTheory_AutomorphicForms_ReductionSiegel
import Definitions.hex_07.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalNormLeOfOscillationScaledUnipFDStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
open scoped NumberField.AdeleRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cuspidal_norm_le_of_oscillation_scaledUnipFD : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a r : ℕ), 0 < r → r < a →
    ∀ φ : GA E a → ℂ, (∀ γ g, φ (ratGL E a γ * g) = φ g) → IsCuspidal φ → Continuous φ →
    ∀ M : ℕ, 0 < M → ∀ (x : GA E a) (B : ℝ),
      (∀ X ∈ GroundTheory.Automorphic.scaledUnipFD E a r M, ‖φ (unip X * x) - φ x‖ ≤ B) → ‖φ x‖ ≤ B := by sorry
