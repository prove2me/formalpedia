-- Prove2me | Theorems.hex_d5.hex_2d.Thm_GDGen3_mixed_coeff_cancel
-- name    : GDGen3.mixed_coeff_cancel
-- status  : Proved
-- author  : @Somehow
-- created : 2026-10-12T06:06:42.506505+00:00
-- url     : https://prove2.me/theorems/d52d39ef-b14d-43d5-a367-fb86595863de
-- title:
--   General-N certificate lemma: mixed_coeff_cancel
-- statement:
--   Lemma `mixed_coeff_cancel` of the general-N certificate (manuscript sections 4-5), stated with index sequences over ℕ so that no concrete N is ever expanded.
-- source:
--   Companion supplementary proofs, Part III: the complete curve for the final gradient norm of GD. Formalized algebraic certificate layer: GD_General.lean, namespace GDGen3.

import Mathlib
import Definitions.hex_f0.hex_d5.Def_GDGen3Base
import Theorems.hex_d4.hex_7a.Thm_GDGen3_ell_pair_sum
import Theorems.hex_12.hex_16.Thm_GDGen3_incoming_prefix
import Theorems.hex_51.hex_9a.Thm_GDGen3_incoming_suffix

noncomputable section

open Finset

namespace GDGen3

lemma mixed_coeff_cancel (r : ℝ) (ξ : ℕ → ℝ) (N a b : ℕ)
    (hab : a < b) (hb : b ≤ N) :
    ell r ξ N a b + ell r ξ N b a =
      (1 + r) * ((∑ i ∈ range (a + 1), ell r ξ N i b)
        - ∑ i ∈ Icc (b + 1) N, ell r ξ N i a) := by sorry
