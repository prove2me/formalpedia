-- Prove2me | Theorems.hex_9c.hex_71.Thm_GlobalTheory_T_cuspidal_harishChandraFiniteForm_bounded_detNormBand
-- name    : GlobalTheory.T.cuspidal_harishChandraFiniteForm_bounded_detNormBand
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T21:10:41.676187+00:00
-- url     : https://prove2.me/theorems/9c718cb0-e989-5058-891b-d11132faf096
-- title:
--   T: cuspidal harish Chandra Finite Form bounded det Norm Band
-- statement:
--   The T construction uses the cuspidal harish Chandra Finite Form bounded det Norm Band property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalHarishChandraFiniteFormBoundedDetNormBanStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CuspidalHarishChandraFiniteFormBoundedDetNormBanStatement.lean#L6-L7

import Mathlib
import Definitions.hex_f1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalHarishChandraFiniteFormBoundedDetNormBan
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemBand
import Definitions.hex_8f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspidalHarishChandraFiniteFormBoundedDetNormBanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep GlobalTheory.HCF Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.cuspidal_harishChandraFiniteForm_bounded_detNormBand : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (L : Subgroup (GL (Fin a) (Af E))), IsOpen (L : Set (GL (Fin a) (Af E))) → ∀ W : Submodule ℂ (Kinf E a → ℂ), FiniteDimensional ℂ W → ∀ X : Set (Module.End ℂ (Sm E a) → ℂ), X.Finite → ∀ N : ℕ, ∀ φ ∈ Submodule.span ℂ (formsGL E a L W X N), IsCuspidal φ.1 → ∃ M : ℝ, ∀ g ∈ band E a, ‖φ.1 g‖ ≤ M := by sorry
