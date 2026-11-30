-- Prove2me | Theorems.hex_d5.hex_e2.Thm_UpperTheory_TP_RP_tprodNe
-- name    : UpperTheory.TP.RP.tprodNe
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:27:45.750184+00:00
-- url     : https://prove2.me/theorems/d5e2135e-4ce5-4ffb-b749-1dfae97fde71
-- title:
--   RP: tprod Ne
-- statement:
--   The RP construction uses the tprod Ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/TprodNe.lean#L5-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/BlockDeterminants/ExponentialEntries/TprodNe.lean#L5-L18

import Mathlib
import Definitions.hex_1d.hex_ac.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_BlockDeterminants_ExponentialEntries_TprodNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct

theorem UpperTheory.TP.RP.tprodNe :
    ∀ {ι : Type} [Fintype ι] {V : ι → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] (f : ∀ i, V i), (∀ i, f i ≠ 0) → PiTensorProduct.tprod ℂ f ≠ 0 := by sorry
