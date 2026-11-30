-- Prove2me | Theorems.hex_87.hex_e8.Thm_GlobalTheory_KFiniteVectors_mem_kFiniteVectors
-- name    : GlobalTheory.KFiniteVectors.mem_kFiniteVectors
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:14:52.24844+00:00
-- url     : https://prove2.me/theorems/87e8a0d7-aa17-5170-9e7e-98af1ebf1c19
-- title:
--   KFinite Vectors: mem k Finite Vectors
-- statement:
--   The KFinite Vectors construction uses the mem k Finite Vectors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/IsKStableOnKFiniteVectors.lean#L28-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/IsKStableOnKFiniteVectors.lean#L28-L30

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_61.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsKStableOnKFiniteVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.KFiniteVectors
open Formalism.MainNotions.S
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem GlobalTheory.KFiniteVectors.mem_kFiniteVectors (ε : Fin n → Bool) (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (v : H) :
    v ∈ kFiniteVectors ε σ ↔ IsKFin ε σ v := by sorry
