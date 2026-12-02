-- Prove2me | Theorems.hex_9d.hex_00.Thm_P2M_GlobalTheory_LevNorm_cT_cT__24257192d8ee
-- name    : P2M_GlobalTheory_LevNorm_cT_cT__24257192d8ee
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:23:41.599955+00:00
-- url     : https://prove2.me/theorems/9d00f52b-78a1-43d1-9576-3e82be57b8d0
-- title:
--   P2 M Global Theory Lev Norm c T c T  24257192d8ee: P2 M Global Theory Lev Norm c T c T  24257192d8ee
-- statement:
--   The P2 M Global Theory Lev Norm c T c T  24257192d8ee construction uses the P2 M Global Theory Lev Norm c T c T  24257192d8ee property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsUnitaryIntegralOfSplitPlaceComponent.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsUnitaryIntegralOfSplitPlaceComponent.lean#L26-L27

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_89.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsUnitaryIntegralOfSplitPlaceComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.UG Formalism.L2.DIV GlobalTheory.LevNorm
open GlobalTheory GlobalTheory.LevNorm
variable {R : Type} [CommRing R] {n : ℕ}

theorem P2M_GlobalTheory_LevNorm_cT_cT__24257192d8ee (τ : R →+* R) (hτ : ∀ x, τ (τ x) = x) (M : Matrix (Fin n) (Fin n) R) : cT τ (cT τ M) = M := by sorry

alias «GlobalTheory».«LevNorm».«cT_cT'» := P2M_GlobalTheory_LevNorm_cT_cT__24257192d8ee
