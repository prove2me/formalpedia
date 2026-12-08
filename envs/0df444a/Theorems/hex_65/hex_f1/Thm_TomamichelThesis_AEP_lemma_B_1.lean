-- Prove2me | Theorems.hex_65.hex_f1.Thm_TomamichelThesis_AEP_lemma_B_1
-- name    : TomamichelThesis.AEP.lemma_B_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:35:20.806726+00:00
-- url     : https://prove2.me/theorems/65f1f2ad-e586-55d2-a842-867e0acdf783
-- title:
--   Lemma B.1 — quasi-entropies are invariant under isometries (corrected: $S_f(A\,|\,B)$ read as $S_f(A\|B)$)
-- statement:
--   Let $U:\mathcal H\to\mathcal H^\prime$ be an isometry and $f:\mathbb R_0^+\to\mathbb R$ continuous. Then for all $A,B\in\mathcal P(\mathcal H)$, $S_f(A\|B)=S_f(UAU^\dagger\|UBU^\dagger)$: for every $L\in[-\infty,+\infty]$, the limit of Definition 6.1 defining $S_f(A\|B)$ exists and equals $L$ if and only if the one defining $S_f(UAU^\dagger\|UBU^\dagger)$ does.
--
--   Differences from the source:
--   - correction: S_f(A | B) on the left-hand side → S_f(A‖B) (HasQuasiEntropy f A B); reason: typo: Definition 6.1 defines only S_f(A‖B); the proof (p. 159) starts from "S_f(A‖B) = lim ..." and the right-hand side is S_f(·‖·)
--   - encoding: equality of the two quasi-entropies (limits ξ → 0 of Definition 6.1) → ∀ L : EReal, HasQuasiEntropy f A B L ↔ HasQuasiEntropy f (UAU†) (UBU†) L; reason: Definition 6.1 is a limit that need not exist for a general continuous f; equality of limits is stated as: one exists with value L iff the other does
--   - encoding: finite-dimensional Hilbert space H, operators L(H), P(H), S=(H), S≤(H) → Matrix ι ι ℂ over a finite index type ι; P(H) = PosSemidef; S=(H) = IsNormalized (PSD, trace 1); S≤(H) = IsSubnormalized (PSD, 0 < tr ≤ 1); reason: Lean convention for finite-dimensional systems; same instances
--   - encoding: lim_{ξ→0} → limit along ξ → 0⁺ (𝓝[>] 0); reason: B + ξ1 is invertible only for ξ > 0, as the definition requires
-- source:
--   arXiv:1203.2142v2, Lemma B.1, p. 159

import Mathlib
import Definitions.hex_ee.hex_70.Def_TomamichelThesis_AEP_Basic
import Definitions.hex_d6.hex_76.Def_TomamichelThesis_AEP_Entropies

set_option autoImplicit false

open Matrix ComplexOrder Filter Topology

namespace TomamichelThesis.AEP

/-- **Lemma B.1** (Tomamichel, arXiv:1203.2142v2, p. 159, PDF 165; corrected: `S_f(A | B)` read
as `S_f(A‖B)`). Let `U : H → H'` be an isometry. Then, for all f-quasi-entropies and for all
`A, B ∈ P(H)`, `S_f(A‖B) = S_f(UAU†‖UBU†)`.

The equality of the limits of Definition 6.1 is stated as: for every `L ∈ [−∞, +∞]`, the limit
defining `S_f(A‖B)` exists and equals `L` iff the limit defining `S_f(UAU†‖UBU†)` exists and
equals `L`. -/
theorem lemma_B_1 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (U : Matrix κ ι ℂ) (hU : IsIsometry U)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Ici 0))
    (A B : Matrix ι ι ℂ) (hA : A.PosSemidef) (hB : B.PosSemidef) (L : EReal) :
    HasQuasiEntropy f A B L ↔ HasQuasiEntropy f (U * A * Uᴴ) (U * B * Uᴴ) L := by sorry

end TomamichelThesis.AEP
