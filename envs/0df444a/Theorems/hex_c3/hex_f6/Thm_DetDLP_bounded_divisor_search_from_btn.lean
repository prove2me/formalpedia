-- Prove2me | Theorems.hex_c3.hex_f6.Thm_DetDLP_bounded_divisor_search_from_btn
-- name    : DetDLP.bounded_divisor_search_from_btn
-- status  : Proved
-- author  : @Bingsheng
-- created : 2026-11-23T10:46:36.539437+00:00
-- url     : https://prove2.me/theorems/c3f6ec99-7aa1-4bfb-be56-ef81de3d0b94
-- title:
--   Bounded deterministic search for a nontrivial divisor
-- statement:
--   Given the BTN contraction and multiplication-gadget specifications of Theorem 2.2 and Lemma 2.3, there is a deterministic multitape machine computing a function f on binary inputs N≥2. For every composite N, f(N) is a divisor strictly between 1 and N. On prime inputs the function may return any natural number. For n=⌈log₂(N+1)⌉ the time is bounded by 2 to the power K n / √log₂(n), with the safe logarithm convention, and space is polynomial in n. The construction must implement the uniform divisor-test networks and the prefix search on the specified bit encodings.
-- source:
--   S. Liu, B. Zhang and K. Ren, A Deterministic Subexponential-time Algorithm for the Discrete Logarithm Problem, Zhejiang University preprint, 23 November 2026, Proposition 2.6, pp. 10–11.

import Mathlib
import Definitions.hex_8d.hex_b8.Def_DetDLP_BTN

set_option autoImplicit false

namespace DetDLP

open OAI.Algorithms.SubexponentialSAT
open OAI.Algorithms.SubexponentialSAT.Computation
open OAI.Algorithms.SubexponentialSAT.SqrtLogSpace

theorem bounded_divisor_search_from_btn
    (hcontract : ∀ (C A c0 : ℕ), 0 < C → 0 < A → 0 < c0 →
      ∀ (E : PrimitiveMachine) (outE : Fin E.tapeCount),
        ∃ (M : PrimitiveMachine) (outM : Fin M.tapeCount) (K : ℕ),
          ∀ (s P0 ℓ : ℕ) (desc : List Bool) (G : BipartiteMultigraph)
            (T : (v : Fin G.nV) → (Fin (G.deg v) → Bool) → TruncPoly P0 ℓ),
            2 ≤ s →
            G.nE ≤ C * s →
            G.nV ≤ s ^ c0 →
            G.maxDeg ≤ Nat.ceil ((s : ℝ) ^ ((9 : ℝ) / 10)) →
            1 ≤ P0 → P0 ≤ C * s →
            1 ≤ ℓ → ℓ ≤ C * s →
            BTNEntryEvaluable desc G P0 ℓ T E outE
              (((s + desc.length : ℕ) : ℝ) ^ c0 * (2 : ℝ) ^ ((A : ℝ) * (s : ℝ) ^ ((9 : ℝ) / 10)))
              (((s + desc.length : ℕ) : ℝ) ^ c0) →
            ∃ w : List Bool,
              EncodesTruncPoly P0 ℓ w (BTNContract G T) ∧
              RunsWithin M outM (encodeBTNInstance desc G s P0 ℓ) w
                (btnTimeBound K (s + desc.length) s)
                (polyBound K (s + desc.length)))
    (hmult : ∃ (E : PrimitiveMachine) (outE : Fin E.tapeCount) (K : ℕ),
      ∀ d : ℕ, 1 ≤ d →
        ∃ (G : BipartiteMultigraph)
          (T : (v : Fin G.nV) → (Fin (G.deg v) → Bool) → Bool)
          (ext : Fin (4 * d) → Fin G.nE),
          G.nE < 1100 * (d + 1) ∧
          (G.maxDeg : ℝ) < 136 * ((d : ℝ) + 1) ^ ((3 : ℝ) / 4) ∧
          (G.nV : ℝ) ≤ polyBound K d ∧
          BoolBTNEntryEvaluable (countWord d) G T E outE (polyBound K d) (polyBound K d) ∧
          IsParsimonious G T ext (fun x =>
            bitsToNat (fun i : Fin d => x ⟨i.val, by omega⟩) *
            bitsToNat (fun i : Fin d => x ⟨d + i.val, by omega⟩) =
            bitsToNat (fun i : Fin (2 * d) => x ⟨2 * d + i.val, by omega⟩))) :
    ∃ (f : ℕ → ℕ) (M : PrimitiveMachine) (out : Fin M.tapeCount) (K : ℕ),
      ∀ N : ℕ, 2 ≤ N →
        (¬ N.Prime → 2 ≤ f N ∧ f N < N ∧ f N ∣ N) ∧
        let n := bitLen (N+1)
        RunsWithin M out (countWord N) (countWord (f N))
          ((2 : ℝ) ^ ((K : ℝ) * (n : ℝ) / Real.sqrt (logSafe (n : ℝ)))) (polyBound K n) := by sorry

end DetDLP
