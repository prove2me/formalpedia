-- Prove2me | Theorems.hex_74.hex_52.Thm_AdvFTQC_AlphabetReduction_lemma_7_14
-- name    : AdvFTQC.AlphabetReduction.lemma_7_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-09T09:03:25.388975+00:00
-- url     : https://prove2.me/theorems/74524c40-1736-5d41-ac1b-4c8328342ad0
-- title:
--   Lemma 7.14 — the concatenated code $(C,\mathrm{Enc})\diamond(C',\mathrm{Enc}')$ has distance $\ge dd'$ (corrected: printed 'distance $dd'$')
-- statement:
--   Let $q$ be a prime power, $\kappa\in\mathbb N$ and $q'=q^\kappa$. Let $C$ be an $[[n,\kappa,d]]_q$ CSS non-subsystem code with CSS encoding map $\mathrm{Enc}$, and $C'$ an $[[n',k',d']]_{q'}$ CSS non-subsystem code with CSS encoding map $\mathrm{Enc}'$. Then the concatenated code $\tilde C$ of Definition 7.13 has distance $\ge dd'$.
--
--   Distances are in $\mathbb N\cup\{\infty\}$, with $\infty$ for a code without nontrivial logical operators.
--
--   Differences from the source:
--   - correction: C̃ has distance dd' → dist(C) · dist(C') ≤ dist(C̃); reason: equality is false in general: over F_2 with κ = 1, concatenating the [[3,1,1]] phase-flip code (d_X = 3, d_Z = 1) inside the [[3,1,1]] bit-flip code (d_X = 1, d_Z = 3) gives the [[9,1,3]] Shor code, of distance 3 > 1·1 (DISPROOF.md); the proof sketch (p. 98) proves only ≥ dd', and every use (Lemma 7.15, Corollary 7.18) needs only ≥
--   - encoding: distance d = min{d_X, d_Z} ∈ ℕ → CSSCode.dist in ℕ∞ (⊤ when there is no nontrivial logical operator); reason: mission I's convention; ⊤ · d = ⊤ for d ≥ 1
--   - encoding: q' = q^κ, ϕ_{q,q'}, [[n, κ, d]] → [Algebra F F'], card F' = (card F)^κ, card K = κ, φ : (K → F) ≃ₗ[F] F'; reason: Definition 7.3
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Lemma 7.14, p. 98

import Mathlib
import Definitions.hex_4f.hex_94.Def_AdvFTQC_AlphabetReduction_Concatenation

open scoped BigOperators Matrix

namespace AdvFTQC.AlphabetReduction

/-- **Lemma 7.14** (well known; arXiv:2608.16857v2, p. 98; corrected: distance `≥ dd'`). Let `q` be a
prime power, `κ ∈ ℕ`, `q' = q^κ` (`F = F_q ⊆ F' = F_{q'}`), `ϕ_{q,q'} : F_q^K ≅ F_{q'}` with `|K| = κ`.
Let `C` be a `[[n, κ, d]]_q` CSS non-subsystem code with CSS encoding map `Enc : F_q^K → C_Z/C_X^⊥`
and `C'` an `[[n', k', d']]_{q'}` CSS non-subsystem code with CSS encoding map `Enc'`. Then the
concatenated code `C̃` of Definition 7.13 has distance `≥ d d'` (distances in `ℕ∞`, `∞` for a code
without nontrivial logical operators). The source prints "has distance `dd'`"; equality fails in
general (the 9-qudit Shor code is the concatenation of two repetition codes of distance `1`; see
`DISPROOF.md`), and its proof sketch and every use (Lemma 7.15, Corollary 7.18) give and need `≥`. -/
theorem lemma_7_14 {F F' : Type} [Field F] [Fintype F] [DecidableEq F] [Field F'] [Fintype F']
    [DecidableEq F'] [Algebra F F'] {V K V' K' : Type} [Fintype V] [DecidableEq V] [Fintype K]
    [DecidableEq K] [Fintype V'] [DecidableEq V'] [Fintype K'] [DecidableEq K']
    (κ : ℕ) (hF' : Fintype.card F' = Fintype.card F ^ κ) (hK : Fintype.card K = κ)
    (φ : (K → F) ≃ₗ[F] F')
    (C : EncodedCode F V K Empty) (hC : C.toCSSCode.IsNonSubsystem) (hCenc : C.IsCSSEncoding)
    (C' : EncodedCode F' V' K' Empty) (hC' : C'.toCSSCode.IsNonSubsystem)
    (hC'enc : C'.IsCSSEncoding) :
    C.dist * C'.dist ≤ (concatCode C C' φ).dist := by sorry

end AdvFTQC.AlphabetReduction
