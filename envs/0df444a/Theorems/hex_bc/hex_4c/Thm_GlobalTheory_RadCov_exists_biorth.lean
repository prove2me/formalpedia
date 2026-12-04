-- Prove2me | Theorems.hex_bc.hex_4c.Thm_GlobalTheory_RadCov_exists_biorth
-- name    : GlobalTheory.RadCov.exists_biorth
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T07:05:09.645483+00:00
-- url     : https://prove2.me/theorems/bc4c70b4-bdbf-523a-86b0-f082e9463079
-- title:
--   Rad Cov: exists biorth
-- statement:
--   The Rad Cov construction uses the exists biorth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsBiorthogonalFrameOfSaturatedFlag.lean#L9-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsBiorthogonalFrameOfSaturatedFlag.lean#L9-L70

import Mathlib
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsComplOfSaturated
import Definitions.hex_87.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasSignatureComplement
import Definitions.hex_c9.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsBiorthogonalFrameOfSaturatedFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
open GlobalTheory GlobalTheory.RadCov

theorem GlobalTheory.RadCov.exists_biorth {E : Type} [Field E] {n m : ℕ} {r : ℕ → ℕ}
    (T : ∀ b, Matrix (Fin n) (Fin (r b)) E) (hr : ∀ b, m ≤ b → r b = 0)
    (hn : n = ∑ b ∈ Finset.range m, r b)
    (hs : ∀ y : Fin n → E, ∃ u : ∀ b, Fin (r b) → E, y = ∑ b ∈ Finset.range m, T b *ᵥ u b) :
    ∃ T' : ∀ b, Matrix (Fin (r b)) (Fin n) E, Biorth r m T T' := by sorry
