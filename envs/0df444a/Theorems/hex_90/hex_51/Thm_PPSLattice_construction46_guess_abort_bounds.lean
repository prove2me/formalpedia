-- Prove2me | Theorems.hex_90.hex_51.Thm_PPSLattice_construction46_guess_abort_bounds
-- name    : PPSLattice.construction46_guess_abort_bounds
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T22:34:51.298119+00:00
-- url     : https://prove2.me/theorems/9051ec5c-789e-5dcc-8ea6-4a1d3bc9a623
-- title:
--   Adaptive nonce-collision bound for Construction 4.6
-- statement:
--   For both published PPS experiments and either challenge bit, aborting on a query that repeats the challenge nonce can reduce the adversary’s acceptance probability by at most its activation bound times 2 to the negative security parameter.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, STOC 2027 submission. Lemmas 4.14 and 4.25, and the corresponding edges in Theorem 4.26.

import Definitions.hex_09.hex_18.Def_PPSLattice_FigParts
import Mathlib
import Definitions.hex_59.hex_05.Def_PPSLattice_ppsRun
import Definitions.hex_0c.hex_9c.Def_PPSLattice_construction46
import Definitions.hex_42.hex_dc.Def_PPSLattice_GuessAndNonceGames

open QAlgorithms.Complexity
open scoped ENNReal BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace PPSLattice

theorem construction46_guess_abort_bounds (P : Params) (K : Str → RestrictedDec.Circuit)
    (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (H : HomEval) (F : SEPRF) (G : Garb)
    (payload : Bool) (A : RestrictedDec.Adversary) (lam : ℕ) (b : Bool) :
    let E := construction46 P K sC H F G
    let g := ppsGuess payload E A lam b
    let f := ppsGuessAbortNonce payload E A lam b
    f true ≤ g true ∧ g true ≤ f true + ((A.p.eval lam : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞)^lam)⁻¹ := by sorry

end PPSLattice
