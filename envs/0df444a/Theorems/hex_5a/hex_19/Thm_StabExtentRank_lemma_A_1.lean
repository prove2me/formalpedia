-- Prove2me | Theorems.hex_5a.hex_19.Thm_StabExtentRank_lemma_A_1
-- name    : StabExtentRank.lemma_A_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:45:21.020586+00:00
-- url     : https://prove2.me/theorems/5a190c11-de67-52dd-8d34-f8e0d8257235
-- title:
--   Lemma A.1 — affine phase normal form
-- statement:
--   Let $|s\rangle$ be a normalized stabilizer state on $m$ qubits whose computational support has codimension $t$.
--
--   1. Its support is an affine space $A=\{x:Mx=b\}$ given by $t$ independent equations over $\mathbb F_2$, and up to a global phase
--   $$|s\rangle=2^{t/2}\,\Pi_AD|+^m\rangle,\tag{A.1}$$
--   with $D$ a diagonal Clifford on all $m$ qubits and $\Pi_A=\sum_{x\in A}|x\rangle\langle x|$.
--   2. $|s\rangle$ is a linear combination of $2^t$ full-support stabilizer states $D'|+^m\rangle$ with $D'$ diagonal Clifford.
--   3. $2^t=|G_s\cap Z_m|$.
--
--   This normal form drives the full-support reduction of Proposition B.1.
--
--   Differences from the source:
--   - reading: s whose computational support has codimension t → there exist t, an 𝔽₂ matrix M with t linearly independent rows and b, with support {x : M x = b}, and clauses (i)-(iii) hold for this t; reason: clause (i) asserts the support is affine; its codimension t is then the number of independent equations
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Lemma A.1, p. 28

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic
import Definitions.hex_29.hex_ae.Def_StabExtentRank_NormalForm

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

/-- Lemma A.1 (Affine phase normal form; arXiv:2610.06819v1, pp. 28-29). Let `s` be a normalized
stabilizer state on `m` qubits. (i) Its computational support is an affine space
`A = {x : M x = b}` cut out by `t` independent equations (codimension `t`), and up to a global
phase `s = 2^{t/2} Π_A D |+^m⟩` (eq. (A.1)) with `D` a diagonal Clifford; (ii) `s` is a linear
combination of `2^t` states `D' |+^m⟩` with `D'` diagonal Clifford; (iii) `2^t = |G_s ∩ Z_m|`. -/
theorem lemma_A_1 {m : ℕ} (s : QState m) (hs : IsStabilizerState s) :
    ∃ (t : ℕ) (M : Matrix (Fin t) (Fin m) (ZMod 2)) (b : Fin t → ZMod 2),
      LinearIndependent (ZMod 2) (fun i => M i) ∧
      (∀ x : Bits m, s x ≠ 0 ↔ M *ᵥ bitVec x = b) ∧
      (∃ (θ : ℝ) (D : Op m), IsDiagClifford D ∧
        s = Complex.exp (θ * Complex.I) •
          ((((2 : ℝ) ^ ((t : ℝ) / 2) : ℝ) : ℂ) •
            ((suppProj {y | M *ᵥ y = b} * D) *ᵥ plusState m))) ∧
      (∃ (c : Fin (2 ^ t) → ℂ) (D' : Fin (2 ^ t) → Op m), (∀ j, IsDiagClifford (D' j)) ∧
        s = ∑ j, c j • (D' j *ᵥ plusState m)) ∧
      2 ^ t = (pfStabGroup s ∩ zClasses m).ncard := by sorry

end StabExtentRank
