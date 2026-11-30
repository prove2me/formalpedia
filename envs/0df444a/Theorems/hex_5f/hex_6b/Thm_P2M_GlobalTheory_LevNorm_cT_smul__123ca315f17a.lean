-- Prove2me | Theorems.hex_5f.hex_6b.Thm_P2M_GlobalTheory_LevNorm_cT_smul__123ca315f17a
-- name    : P2M_GlobalTheory_LevNorm_cT_smul__123ca315f17a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T23:32:25.964894+00:00
-- url     : https://prove2.me/theorems/5f6b64fc-3903-54dc-b7dd-60dca750e5e1
-- title:
--   P2 M Global Theory Lev Norm c T smul  123ca315f17a: P2 M Global Theory Lev Norm c T smul  123ca315f17a
-- statement:
--   The P2 M Global Theory Lev Norm c T smul  123ca315f17a construction uses the P2 M Global Theory Lev Norm c T smul  123ca315f17a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsUnitaryIntegralOfSplitPlaceComponent.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsUnitaryIntegralOfSplitPlaceComponent.lean#L20-L21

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

theorem P2M_GlobalTheory_LevNorm_cT_smul__123ca315f17a (τ : R →+* R) (a : R) (M : Matrix (Fin n) (Fin n) R) : cT τ (a • M) = τ a • cT τ M := by sorry

alias «GlobalTheory».«LevNorm».«cT_smul'» := P2M_GlobalTheory_LevNorm_cT_smul__123ca315f17a
