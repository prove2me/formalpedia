-- Prove2me | Theorems.hex_67.hex_bf.Thm_GlobalTheory_LeviUnip_sum_col_mem
-- name    : GlobalTheory.LeviUnip.sum_col_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:31:18.324867+00:00
-- url     : https://prove2.me/theorems/67bfb5e1-edaf-5089-a908-bc5c5f8564ff
-- title:
--   Levi Unip: sum col mem
-- statement:
--   The Levi Unip construction uses the sum col mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagStabilizerMulInvLeviComponentMemUnipotent.lean#L42-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FlagStabilizerMulInvLeviComponentMemUnipotent.lean#L42-L49

import Mathlib
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_f9.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagStabilizerMulInvLeviComponentMemUnipotent
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
open Formalism.REAL (Jm UJ Jm_mul_self Jm_conjTranspose)
open GlobalTheory GlobalTheory.LeviUnip
variable {n n₀ a : ℕ} {j : Fin a → ℕ}

theorem GlobalTheory.LeviUnip.sum_col_mem {B : ∀ i, Matrix (Fin n) (Fin (j i)) ℂ} {W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)}
    (hB : SpansFlag B W) {k : Fin (a + 1)} {r : ℕ} (q : ∀ i, Matrix (Fin (j i)) (Fin r) ℂ)
    (hq : ∀ i : Fin a, ¬ i.castSucc < k → q i = 0) (u : Fin r → ℂ) : (∑ i, B i * q i) *ᵥ u ∈ W k := by sorry
