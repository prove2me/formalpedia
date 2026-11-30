-- Prove2me | Theorems.hex_a0.hex_6b.Thm_GlobalTheory_T_finite_of_residue_finite_complete
-- name    : GlobalTheory.T.finite_of_residue_finite_complete
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:29:33.426927+00:00
-- url     : https://prove2.me/theorems/a06b7d68-3916-403a-9f79-903d2ea5cd86
-- title:
--   T: finite of residue finite complete
-- statement:
--   The T construction uses the finite of residue finite complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteOfResidueFiniteCompleteStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteOfResidueFiniteCompleteStatement.lean#L6-L7

import Mathlib
import Definitions.hex_62.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteOfResidueFiniteComplete
import Mathlib
import Definitions.hex_12.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteOfResidueFiniteCompleteStatement
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_of_residue_finite_complete : ∀ {B R : Type} [CommRing B] [IsLocalRing B] [IsNoetherianRing B] [CommRing R] [IsLocalRing R] (ψ : B →+* R), IsAdicComplete (maximalIdeal B) B → IsAdicComplete (maximalIdeal R) R → (maximalIdeal B).map ψ = maximalIdeal R → ((residue R).comp ψ).Finite → ψ.Finite := by sorry
