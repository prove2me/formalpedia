-- Prove2me | Theorems.hex_76.hex_29.Thm_ProofCryptoSynergy_Supplement_theorem_46
-- name    : ProofCryptoSynergy.Supplement.theorem_46
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-11-16T06:52:47.75524+00:00
-- url     : https://prove2.me/theorems/76298022-9894-491f-9307-c0d3805e1ad0
-- title:
--   Theorem 46 — NP-hardness of Total-Learn from iO, NIWI and no i.o. optimal proof system
-- statement:
--   Assume that subexponentially secure iO and a subexponentially secure NIWI exist, and that there is no infinitely-often subexponentially optimal proof system. Then there is a polynomial $s'$ such that for all subexponential functions $g'$ and $(\varepsilon')^{-1}$, there is a deterministic polynomial-time half-Levin reduction from SAT to
--   $$\mathrm{Total\text{-}Learn}_{g',\varepsilon'}[s'].$$
--
--   This is the main technical step towards the NP-hardness of implicit MCSP.
--
--   Differences from the source:
--   - encoding: polynomial p(n) = n^c, c ≥ 1, with parameters s, g, ε⁻¹ : ℕ → ℕ → IsPolyFn: n ↦ ⌊n^c⌋, real c ≥ 1; reason: Definitions 21–27 take the parameters ℕ-valued; circuit sizes are naturals, so the floor changes no bound
--   - encoding: Pr < 1/2 + ε(n) → (Pr − 1/2)·ε⁻¹(n) < 1, the parameter being ε⁻¹ : ℕ → ℕ; reason: Definition 21 takes ε⁻¹ as the parameter; no division, and ε⁻¹(n) = 0 (ε undefined) is not the hardest case
--   - encoding: promise problems over strings (Definition 3); SAT with witness relation φ(w) = 1 → witness relations on sampling circuits and circuits, R_N containing the invalid instances; SAT witnesses with |w| ≤ |φ|; reason: N is exactly the set of no-instances; every variable index of φ is below |φ|, so SAT’s Y and N are unchanged
--   - encoding: polynomial-time (runtime at most n^c) → step bound (n+2)^c in |φ|, c ∈ ℕ, on the published OracleTM; reason: the same class of bounds; avoids the zero bound at n = 0
--   - encoding: subexponential g′, (ε′)⁻¹ → g′, ε′⁻¹ : ℕ → ℕ with the published IsSubexp (eventual bound 2^{n^{1/c}} for each c); reason: the base mission’s reading of §2.1; no positivity is added, the problems are monotone
--   - encoding: a poly(n)-size circuit E sampling (x, b) → every output of the reduction has description length at most (n+2)^c, n its input length, for one constant c (PolySizeOut / RandPolySizeOut); reason: “poly(n)-size” names no polynomial, so one polynomial per reduction; n + 2 avoids the zero bound at n = 0
-- source:
--   Goldberg, Juvekar, Kabanets, Synergies between Proof Complexity and Cryptography, preprint (STOC 2027 submission, version of 2026-11-02, sha256 a39bb3f0…), Theorem 46, p.38 (PDF 40)

import Mathlib
import Definitions.hex_94.hex_4a.Def_ProofCryptoSynergy_IsSubexp
import Definitions.hex_60.hex_f5.Def_ProofCryptoSynergy_SubexpIOExists
import Definitions.hex_65.hex_46.Def_ProofCryptoSynergy_NIWIScheme
import Definitions.hex_5a.hex_17.Def_ProofCryptoSynergy_NoIoSubexpOptimalPPS
import Definitions.hex_88.hex_01.Def_ProofCryptoSynergy_Supplement_IsPolyFn
import Definitions.hex_1c.hex_9a.Def_ProofCryptoSynergy_Supplement_CGL
import Definitions.hex_7c.hex_1e.Def_ProofCryptoSynergy_Supplement_DetHalfLevin

open KarpLiptonOM LaconicBarrier ProofCryptoSynergy

namespace ProofCryptoSynergy.Supplement

/-- **Theorem 46 (NP-hardness of Total-Learn)** (Goldberg, Juvekar, Kabanets, *Synergies between Proof Complexity and Cryptography*, preprint (STOC 2027 submission, version of 2026-11-02, sha256 a39bb3f0…), p.38 (PDF 40)). Assume subexponentially secure iO and a subexponentially secure NIWI exist and
there is no infinitely-often subexponentially optimal proof system. Then there exists a polynomial `s'` such
that there is a deterministic polynomial-time half-Levin reduction from SAT to `Total-Learn_{g',ε'}[s']`,
where `g'` and `(ε')⁻¹` are arbitrary subexponential functions.

**Formalization Note** `s'` is chosen before `g'` and `(ε')⁻¹`; the reduction may depend on them.
"Subexponential" is the published `IsSubexp` (no positivity is required: the problems are monotone).
"Polynomial-time" is a step bound `(n+2)^c` in `|φ|`.
The NIWI is the published `SubexpNIWIExists` (deterministic polynomial-time verifier).
The output samplers are instances of polynomial size in their input length (`PolySizeOut`; the
definitions of the learning problems: "a poly(n)-size circuit `E`"). -/
theorem theorem_46 :
    SubexpIOExists → SubexpNIWIExists → NoIoSubexpOptimalPPS →
      ∃ s : ℕ → ℕ, IsPolyFn s ∧ ∀ g εinv : ℕ → ℕ,
        IsSubexp (fun n => (g n : ℝ)) → IsSubexp (fun n => (εinv n : ℝ)) →
        ∃ (c : ℕ) (f : List Bool → Samp) (gw : List Bool → List Bool → Wit),
          DetHalfLevin (TotalLearn s g εinv) (fun n => (n + 2) ^ c) f gw ∧ PolySizeOut f := by sorry

end ProofCryptoSynergy.Supplement
