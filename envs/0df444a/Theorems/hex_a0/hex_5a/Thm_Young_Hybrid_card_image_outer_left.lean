-- Prove2me | Theorems.hex_a0.hex_5a.Thm_Young_Hybrid_card_image_outer_left
-- name    : Young.Hybrid.card_image_outer_left
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:20:54.140882+00:00
-- url     : https://prove2.me/theorems/a05a471e-1049-5253-85d4-197247f16753
-- title:
--   For fixed q2, few outer tuples
-- statement:
--   For fixed $q_2$, few outer tuples.
--
--   **Role.** Part of the Lean formalisation of M. P. Young, *The large sieve for self-dual Eisenstein series of varying levels*, Acta Arith. (2024), arXiv:2208.03358, module `Multiplicity`.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/ErdosMath/blob/b193a61cf816dd758b6a55b000b3be0569e3005a/Young/Young/Hybrid/Multiplicity.lean#L249-L255

import Definitions.hex_7f.hex_41.Def_Young_Hybrid_Multiplicity
import Definitions.hex_e4.hex_f5.Def_Young_Hybrid_QSplit
import Mathlib

open Finset Real
open Young
open Young.Hybrid

theorem Young.Hybrid.card_image_outer_left (q₂ : ℕ) {Q : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 Q) :
    #(A.image fun q₁ ↦ outer q₁ q₂) ≤ #(smoothSet q₂ Q) := by sorry
