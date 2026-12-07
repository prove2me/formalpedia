-- Prove2me | Theorems.hex_72.hex_8c.Thm_GlobalTheory_FockInclK_exp_extMat_apply_of_ne
-- name    : GlobalTheory.FockInclK.exp_extMat_apply_of_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:51:41.115805+00:00
-- url     : https://prove2.me/theorems/728c5981-567b-5f1e-a29c-df4f4e7df86f
-- title:
--   Fock Incl K: exp ext Mat apply of ne
-- statement:
--   The Fock Incl K construction uses the exp ext Mat apply of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenvectorFixedByCompactCommuting.lean#L10-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenvectorFixedByCompactCommuting.lean#L10-L20

import Mathlib
import Definitions.hex_81.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IncMatTransposeConjTranspose
import Definitions.hex_89.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenvectorFixedByCompactCommuting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.FockIncl GlobalTheory.FockInclK
noncomputable section
open GlobalTheory GlobalTheory.FockInclK

theorem GlobalTheory.FockInclK.exp_extMat_apply_of_ne {R S : ℕ} (r₀ : Fin (R + 1)) (s₀ : Fin (S + 1)) (Y : Mat R S)
    (b : Ix (R + 1) (S + 1)) (hb : ∀ c, b ≠ skipIx r₀ s₀ c) (a : Ix (R + 1) (S + 1)) :
    NormedSpace.exp (extMat r₀ s₀ Y) a b = if a = b then 1 else 0 := by sorry
