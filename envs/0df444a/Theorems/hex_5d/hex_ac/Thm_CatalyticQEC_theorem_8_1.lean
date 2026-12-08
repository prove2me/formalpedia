-- Prove2me | Theorems.hex_5d.hex_ac.Thm_CatalyticQEC_theorem_8_1
-- name    : CatalyticQEC.theorem_8_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:52:53.173404+00:00
-- url     : https://prove2.me/theorems/5dac2780-311e-58d8-b163-df6c3622e5a6
-- title:
--   Theorem 8.1 (corrected: (b) needs n ≥ 1 and d ≥ 2) — extending and puncturing EAQEC codes
-- statement:
--   (a) If $C\le(\mathbb Z_2)^{2n}$ is an $[[n,k,d;c]]$ code with $k\ge1$ (distance at least $d$), then for some $c'$ and $d'\ge d$ there is an $[[n+1,k-c+c'-1,d';c']]$ code $C'\le(\mathbb Z_2)^{2(n+1)}$ with $k-c+c'-1\ge1$. (b) If $C$ is a non-degenerate $[[n,k,d;c]]$ code (every nonzero element of weight $\ge d$) with $n\ge1$ and $d\ge2$, then for some $c'$ there is an $[[n-1,k-c+c'+1,d-1;c']]$ code $C'\le(\mathbb Z_2)^{2(n-1)}$: its distance is at least $d-1$, every nonzero element of $C'$ has weight $\ge d-1$, and some nonzero element has weight exactly $d-1$ whenever some nonzero element of $C$ has weight exactly $d$.
--
--   Differences from the source:
--   - reading: "Suppose an [[n, k, d; c]] code exists" / "an [[n + 1, k − c + c′ − 1, d′; c′]] code exists" → IsCodeParams with HasDistance C d and k ≥ 1; the new code has k′ = k − c + c′ − 1 ≥ 1 and HasDistance C′ d′; reason: the Sec. 2.4 distance exists only for k ≥ 1 (unbounded for k = 0)
--   - correction: (b) for every non-degenerate [[n, k, d; c]] code → hypotheses n ≥ 1 and d ≥ 2; reason: puncturing deletes the first qubit (needs n ≥ 1) and keeps dim C only if no codeword has weight 1; counterexample for d = 1: n = 1, C = (Z2)^2 (k = 1, c = 0, non-degenerate with d = 1), no subspace of (Z2)^0 has dimension 2 = (n − 1) + k′ − c′ with k′ = k − c + c′ + 1; for n = 0 there is no code on −1 qubits
--   - reading: (b) distance d − 1 → HasDistance C′ (d − 1), IsNondegDist C′ (d − 1) (every nonzero element of C′ has weight ≥ d − 1), and weight d − 1 attained when C attains weight d; k′ = 0 is allowed; reason: the proof says "the minimum distance between the codewords of C decreases by at most 1"; the paper's own non-degenerate [[3, 1, 3; 2]] code (Sec. 7) punctures only to codes with k′ = 0 (C′ = span{ZZ, XX}), where the Sec. 2.4 distance is unbounded, so the distance of the new code is read as its minimum weight, the paper's k = 0 convention ([[8, 0, 4; 0]], p. 27); HasDistance alone would hold vacuously for every isotropic C′
--   - generalization: "an [[n, k, d; c]] code" (distance exactly d) → HasDistance C d in (a) and IsNondegDist C d (minimum weight at least d) in (b); reason: every code of distance exactly d, resp. non-degenerate of distance d, satisfies these hypotheses, so the statement specializes to the source's
--   - encoding: k − c + c′ ± 1 → k′ : ℕ with an equation in ℤ; reason: no truncated subtraction
-- source:
--   arXiv:quant-ph/0608027v2, Theorem 8.1, p. 27

import Mathlib
import Definitions.hex_63.hex_02.Def_CatalyticQEC_Symplectic

/-!
Brun, Devetak, Hsieh, *Catalytic quantum error correction*, arXiv:quant-ph/0608027v2, Theorem 8.1 (p. 27).
-/

set_option autoImplicit false

open Matrix
open scoped BigOperators Kronecker

namespace CatalyticQEC

/-- **Theorem 8.1** (p. 27), with boundary conditions. (a) If an `[[n, k, d; c]]` code exists (`k ≥ 1`), then
an `[[n + 1, k - c + c' - 1, d'; c']]` code exists for some `c'` and `d' ≥ d` (with `k - c + c' - 1 ≥ 1`);
(b) if a non-degenerate `[[n, k, d; c]]` code exists with `n ≥ 1` and `d ≥ 2`, then an
`[[n - 1, k - c + c' + 1, d - 1; c']]` code exists for some `c'`: its distance is at least `d - 1`, every nonzero
element of `C'` has weight `≥ d - 1` (the "minimum distance between the codewords decreases by at most 1"
of the proof), and weight exactly `d - 1` is attained when `C` attains weight `d`. -/
theorem theorem_8_1 :
    (∀ {n k c d : ℕ} (C : Submodule (ZMod 2) (SympVec (Fin n))),
      IsCodeParams n k c C → 1 ≤ k → HasDistance C d →
      ∃ (c' k' d' : ℕ) (C' : Submodule (ZMod 2) (SympVec (Fin (n + 1)))),
        (k' : ℤ) = (k : ℤ) - c + c' - 1 ∧ 1 ≤ k' ∧ d ≤ d' ∧
        IsCodeParams (n + 1) k' c' C' ∧ HasDistance C' d') ∧
    (∀ {n k c d : ℕ} (C : Submodule (ZMod 2) (SympVec (Fin n))),
      IsCodeParams n k c C → 1 ≤ n → 2 ≤ d → IsNondegDist C d →
      ∃ (c' k' : ℕ) (C' : Submodule (ZMod 2) (SympVec (Fin (n - 1)))),
        (k' : ℤ) = (k : ℤ) - c + c' + 1 ∧ IsCodeParams (n - 1) k' c' C' ∧ HasDistance C' (d - 1) ∧
        IsNondegDist C' (d - 1) ∧
        ((∃ u ∈ C, u ≠ 0 ∧ wt u = d) → ∃ u' ∈ C', u' ≠ 0 ∧ wt u' = d - 1)) := by sorry

end CatalyticQEC
