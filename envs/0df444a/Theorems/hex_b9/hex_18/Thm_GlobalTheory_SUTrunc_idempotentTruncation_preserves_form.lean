-- Prove2me | Theorems.hex_b9.hex_18.Thm_GlobalTheory_SUTrunc_idempotentTruncation_preserves_form
-- name    : GlobalTheory.SUTrunc.idempotentTruncation_preserves_form
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:35:50.59922+00:00
-- url     : https://prove2.me/theorems/b9184786-09c1-5c74-963a-06b691d02b79
-- title:
--   SUTrunc: idempotent Truncation preserves form
-- statement:
--   The SUTrunc construction uses the idempotent Truncation preserves form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemClosureSpecialUnitarySupportedAtPlaces.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemClosureSpecialUnitarySupportedAtPlaces.lean#L17-L21

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_d6.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureDivMem
import Definitions.hex_e9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureSpecialUnitarySupportedAtPlaces
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Published
open scoped TensorProduct
open Filter Topology
open GlobalTheory GlobalTheory.SUTrunc
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n] {e : R}

theorem GlobalTheory.SUTrunc.idempotentTruncation_preserves_form (he : e * e = e) {A B J : Matrix n n R} (h : A * J * B = J) :
    (1 + e • (A - 1)) * J * (1 + e • (B - 1)) = J := by sorry
