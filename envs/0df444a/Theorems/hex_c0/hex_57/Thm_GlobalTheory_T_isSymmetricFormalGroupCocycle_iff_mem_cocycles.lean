-- Prove2me | Theorems.hex_c0.hex_57.Thm_GlobalTheory_T_isSymmetricFormalGroupCocycle_iff_mem_cocycles
-- name    : GlobalTheory.T.isSymmetricFormalGroupCocycle_iff_mem_cocycles
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T02:49:43.483979+00:00
-- url     : https://prove2.me/theorems/c05710bf-e60a-54da-90e2-593068c4e522
-- title:
--   T: is Symmetric Formal Group Cocycle iff mem cocycles
-- statement:
--   The T construction uses the is Symmetric Formal Group Cocycle iff mem cocycles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSymmetricFormalGroupCocycleIffMemCocyclesStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSymmetricFormalGroupCocycleIffMemCocyclesStatement.lean#L9-L10

import Mathlib
import Definitions.hex_96.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymmetricFormalGroupCocycleIffMemCocycles
import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_75.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSymmetricFormalGroupCocycleIffMemCocyclesStatement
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

theorem GlobalTheory.T.isSymmetricFormalGroupCocycle_iff_mem_cocycles : ∀ (p : ℕ) (k : Type) [CommRing k] (d : ℕ) (G : PDivGroup p k) (c : Chart G d), ∀ (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) k), c.IsLawOf μ → ∀ s, IsCoc μ s ↔ (fun n => c.ev₂ n s) ∈ G.cocycles := by sorry
