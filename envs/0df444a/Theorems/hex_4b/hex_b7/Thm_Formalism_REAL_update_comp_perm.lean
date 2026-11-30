-- Prove2me | Theorems.hex_4b.hex_b7.Thm_Formalism_REAL_update_comp_perm
-- name    : Formalism.REAL.update_comp_perm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T10:25:30.911107+00:00
-- url     : https://prove2.me/theorems/4bb70890-1260-4010-bab8-bdd2badc983b
-- title:
--   REAL: update comp perm
-- statement:
--   The REAL construction uses the update comp perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/RealPlaceAnalysis/RealPlaceTaylor/FirstSlotSliceSlotMixedCasimirZero.lean#L258-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/RealPlaceAnalysis/RealPlaceTaylor/FirstSlotSliceSlotMixedCasimirZero.lean#L258-L265

import Definitions.hex_39.hex_20.Def_Formalism_RealPlaceAnalysis_StatementU
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
open Finset
noncomputable section
open Formalism Formalism.REAL
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {n j : ℕ}

theorem Formalism.REAL.update_comp_perm {X : Type*} (σ : Equiv.Perm (Fin j)) (α : Fin j → X) (i : Fin j) (x : X) :
    (fun k => Function.update α i x (σ k)) = Function.update (fun k => α (σ k)) (σ.symm i) x := by sorry
