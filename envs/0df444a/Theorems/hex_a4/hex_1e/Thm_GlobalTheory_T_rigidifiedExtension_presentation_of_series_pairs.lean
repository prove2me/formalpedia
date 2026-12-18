-- Prove2me | Theorems.hex_a4.hex_1e.Thm_GlobalTheory_T_rigidifiedExtension_presentation_of_series_pairs
-- name    : GlobalTheory.T.rigidifiedExtension_presentation_of_series_pairs
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T03:10:07.266315+00:00
-- url     : https://prove2.me/theorems/a41e2a93-7c46-5f41-ace4-99a44ac166bc
-- title:
--   T: rigidified Extension presentation of series pairs
-- statement:
--   The T construction uses the rigidified Extension presentation of series pairs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidifiedExtensionPresentationOfSeriesPairsStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidifiedExtensionPresentationOfSeriesPairsStatement.lean#L9-L10

import Mathlib
import Definitions.hex_9e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedExtensionPresentationOfSeriesPairs
import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_05.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedExtensionPresentationOfSeriesPairsStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rigidifiedExtension_presentation_of_series_pairs : ∀ (p : ℕ) (k : Type) [CommRing k] (d : ℕ) (G : PDivGroup p k) (c : Chart G d), ∀ (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) k) (ρ : MvPowerSeries (Fin d ⊕ Fin d) k × (Fin d → k) →ₗ[k] G.RigExt), c.IsLawOf μ → (∀ s w (z : G.cocycles) (u : G.omega), (∀ n, z.1 n = c.ev₂ n s) → (∀ n, u.1 n = ∑ i, w i • dUnit k (c.x n i)) → ρ (s, w) = G.rigMk (z, u)) → IsRigOf μ ρ := by sorry
