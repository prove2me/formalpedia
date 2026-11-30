-- Prove2me | Theorems.hex_4b.hex_14.Thm_GlobalTheory_FockTensor_ext_orbit
-- name    : GlobalTheory.FockTensor.ext_orbit
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T09:41:18.104515+00:00
-- url     : https://prove2.me/theorems/4b14da25-a057-493b-b665-02602ce0e45e
-- title:
--   Fock Tensor: ext orbit
-- statement:
--   The Fock Tensor construction uses the ext orbit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsTensorEmbedding.lean#L8-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsTensorEmbedding.lean#L8-L40

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
import Definitions.hex_7c.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTensorEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory GlobalTheory.FockTensor

theorem GlobalTheory.FockTensor.ext_orbit {p q : ℕ} {T : GrpData p q} (D : DSRep T) (u : D.U.H) (hu : u ≠ 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (A B : D.U.H →L[ℂ] E)
    (h : ∀ g, A (D.U.π g u) = B (D.U.π g u)) : A = B := by sorry
