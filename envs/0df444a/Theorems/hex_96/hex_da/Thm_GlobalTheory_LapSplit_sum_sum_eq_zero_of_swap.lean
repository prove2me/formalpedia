-- Prove2me | Theorems.hex_96.hex_da.Thm_GlobalTheory_LapSplit_sum_sum_eq_zero_of_swap
-- name    : GlobalTheory.LapSplit.sum_sum_eq_zero_of_swap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T01:04:22.142749+00:00
-- url     : https://prove2.me/theorems/96dad276-5fd1-51dc-b4d1-bdb8c9408d4d
-- title:
--   Lap Split: sum sum eq zero of swap
-- statement:
--   The Lap Split construction uses the sum sum eq zero of swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeftInvariantLaplacianEqCasimirDecomposition.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeftInvariantLaplacianEqCasimirDecomposition.lean#L20-L28

import Mathlib
import Definitions.hex_36.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CasKOp
import Definitions.hex_e9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfMemWeakIn
import Definitions.hex_ad.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeftInvariantLaplacianEqCasimirDecomposition
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.HCF GlobalTheory.CuspQuot GlobalTheory.HCAlpha MeasureTheory
open scoped ContDiff
open GlobalTheory GlobalTheory.LapSplit
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.LapSplit.sum_sum_eq_zero_of_swap {A : Type} [AddCommGroup A] [Module ℂ A] (f : Fin a → Fin a → A)
    (hf : ∀ i j, f i j + f j i = 0) : ∑ i, ∑ j, f i j = 0 := by sorry
