-- Prove2me | Theorems.hex_88.hex_f0.Thm_GlobalTheory_LieONB_exists_orthonormal_basis
-- name    : GlobalTheory.LieONB.exists_orthonormal_basis
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T05:07:35.86308+00:00
-- url     : https://prove2.me/theorems/88f0d3eb-8224-5b6d-b80d-a78985209824
-- title:
--   Lie ONB: exists orthonormal basis
-- statement:
--   The Lie ONB construction uses the exists orthonormal basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalBasis.lean#L253-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsOrthonormalBasis.lean#L253-L263

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.LieONB
variable {n : ℕ}

theorem GlobalTheory.LieONB.exists_orthonormal_basis : ∀ (n : ℕ) (ε : Fin n → Bool), ∃ E : Fin (n ^ 2) → Matrix (Fin n) (Fin n) ℂ, (∀ i, inG ε (E i) ∧ (inK ε (E i) ∨ inP ε (E i))) ∧ (∀ i j, ((E i * (E j)ᴴ).trace).re = if i = j then 1 else 0) ∧ ∀ X, inG ε X → X = ∑ i, ((((X * (E i)ᴴ).trace).re : ℝ) : ℂ) • E i := by sorry
