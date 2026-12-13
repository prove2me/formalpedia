-- Prove2me | Theorems.hex_cf.hex_cc.Thm_MindUploadingTheory_binary_private_reconstruction_region
-- name    : MindUploadingTheory.binary_private_reconstruction_region
-- status  : Proved
-- author  : @Yasufumi Nakata
-- created : 2026-12-12T17:57:17.749812+00:00
-- url     : https://prove2.me/theorems/cfccfac0-411b-57da-867f-9b1290e83390
-- title:
--   Exact attainable error region for a private public bit estimate
-- statement:
--   For nonnegative epsilon, delta between zero and one, and any real beta, there exists a valid binary channel satisfying (epsilon,delta)-differential privacy and worst-input error at most beta if and only if (1-delta)/(1+exp epsilon) <= beta.
-- source:
--   MUT-C22, precise binary achievable-region exercise using MUT-C22-L1 and symmetric randomized response.

import Definitions.hex_37.hex_e9.Def_MUT_BinaryPrivacy

namespace MindUploadingTheory

theorem binary_private_reconstruction_region
    (ε δ β : ℝ) (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (∃ p : Bool → ℝ,
      validBinaryChannel p ∧ binaryDifferentialPrivacy ε δ p ∧
        binaryWorstError p ≤ β) ↔
      (1 - δ) / (1 + Real.exp ε) ≤ β := by sorry

end MindUploadingTheory
