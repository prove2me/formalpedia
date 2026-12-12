-- Prove2me | Theorems.hex_a8.hex_f0.Thm_GlobalTheory_Poinc_Cells_cong_map
-- name    : GlobalTheory.Poinc.Cells.cong_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T09:45:19.54948+00:00
-- url     : https://prove2.me/theorems/a8f05e85-1fe2-5fec-9d55-5b12390937b3
-- title:
--   Cells: cong map
-- statement:
--   The Cells construction uses the cong map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteConesSiegelLevelStructure.lean#L59-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteConesSiegelLevelStructure.lean#L59-L65

import Mathlib
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_14.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMinimiserSystemsSmoothConeStatement
import Definitions.hex_28.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothConeInteriorDefiniteBalancedForm
import Definitions.hex_78.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteConesSiegelLevelStructure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Cells

theorem GlobalTheory.Poinc.Cells.cong_map {N r : ℕ} (f : (Fin r → ℤ) →ₗ[ℤ] (Fin r → ℤ)) {x y : Fin r → ℤ}
    (h : ∀ i, ((x i : ℤ) : ZMod N) = (y i : ZMod N)) (i : Fin r) : ((f x i : ℤ) : ZMod N) = (f y i : ZMod N) := by sorry
