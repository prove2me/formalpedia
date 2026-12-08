-- Prove2me | Theorems.hex_55.hex_03.Thm_SmithSmolinAddExt_convexity_of_bounds
-- name    : SmithSmolinAddExt.convexity_of_bounds
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:24:19.915729+00:00
-- url     : https://prove2.me/theorems/550355b4-a0cf-5f88-a0d7-850689effc6a
-- title:
--   Section III.C, Eqs. (14)-(16): the flagged combination of degradable extensions is a degradable extension and $Q^{(1)}(\mathcal T)\le pQ^{(1)}(\mathcal T_0)+(1-p)Q^{(1)}(\mathcal T_1)$
-- statement:
--   Let $p\in[0,1]$, let $\mathcal T_0,\mathcal T_1:A\to B'$ be degradable extensions of $\mathcal N_0,\mathcal N_1:A\to B$, and let $\mathcal N=p\mathcal N_0+(1-p)\mathcal N_1$. Put $\mathcal T=p\mathcal T_0\otimes|0\rangle\langle0|+(1-p)\mathcal T_1\otimes|1\rangle\langle1|$ (Eq. (14)). Then
--
--   1. $\mathcal T$ is a degradable extension of $\mathcal N$;
--   2. $I_c(\mathcal T,\varphi)=pI_c(\mathcal T_0,\varphi)+(1-p)I_c(\mathcal T_1,\varphi)$ for every input state $\varphi$;
--   3. (Eq. (15)) some input state $\varphi$ attains $Q^{(1)}(\mathcal T)=pI_c(\mathcal T_0,\varphi)+(1-p)I_c(\mathcal T_1,\varphi)$;
--   4. (Eq. (16)) $Q^{(1)}(\mathcal T)\le pQ^{(1)}(\mathcal T_0)+(1-p)Q^{(1)}(\mathcal T_1)$.
--
--   Differences from the source:
--   - encoding: Q(N) = lim_n (1/n) max_φ I_c(N^{⊗n}, φ) (Eq. (1)) → Qcap N = sup_{n ≥ 1} (1/n) Q^(1)(N^{⊗n}); reason: Q^(1)(N^{⊗n}) is superadditive (product inputs) and at most n log₂|B|, so by Fekete's lemma the limit exists and equals the supremum; no default value is involved
--   - encoding: Q^(1)(N) = max_φ I_c(N, φ), I_c defined through a purification (Eqs. (2), (5)) → Q1 N = supremum over density operators φ of S(N(φ)) − S(N̂(φ)), N̂ the complementary channel of the canonical isometric extension, S in bits; reason: for a purification of φ, S(AB) of the output equals S(N̂(φ)) and S(B) = S(N(φ)) (the paper's own form in Eqs. (17), (34)); any isometric extension gives the same entropies; the maximum is attained by compactness
--   - encoding: quantum channels; N = R ∘ T → Kraus-form WildeQIT.QChannel between finite types; N = R ∘ T as equality of the maps on every operator; reason: every finite-dimensional CPTP map has a Kraus form; linear maps that agree on density operators agree on all operators
--   - reading: p, N = pN₀ + (1 − p)N₁ (no range for p) → p ∈ [0, 1]; reason: a convex combination of channels; for p ∉ [0, 1] neither N nor the flagged T is a channel
--   - generalization: Eq. (15) at the optimal input φ of T → the identity I_c(T, φ) = pI_c(T₀, φ) + (1 − p)I_c(T₁, φ) at every input state φ (clause 2), in addition to Eq. (15) at an optimal φ (clause 3); reason: the entropy computation behind (15) (as in Lemma 4's proof) does not use optimality; at an optimal φ clause 2 gives (15)
-- source:
--   Smith, Smolin, Additive extensions of a quantum channel, arXiv:0712.2471v1, Section III.C (convexity of bounds), Eqs. (14)-(16), PDF p. 2

import Mathlib
import Definitions.hex_e0.hex_9a.Def_SmithSmolinAddExt_Extensions
import Definitions.hex_5d.hex_15.Def_SmithSmolinAddExt_Flagged

/-!
Smith, Smolin, *Additive extensions of a quantum channel*, arXiv:0712.2471v1, Section III.C
(convexity of bounds), Eqs. (14)-(16), PDF p. 2.
-/

namespace SmithSmolinAddExt

open WildeQIT

/-- **Section III.C (convexity of bounds), Eqs. (14)-(16)** (arXiv:0712.2471v1, PDF p. 2): "suppose
`T₀` and `T₁` are degradable extensions of `N₀` and `N₁`, respectively. Then,
`T = pT₀ ⊗ |0⟩⟨0| + (1 − p)T₁ ⊗ |1⟩⟨1|` is a degradable extension of `N = pN₀ + (1 − p)N₁`, and
satisfies `Q^(1)(T) = pI_c(T₀, φ) + (1 − p)I_c(T₁, φ) ≤ pQ^(1)(T₀) + (1 − p)Q^(1)(T₁)`", `φ` the
optimal input for `T`.

For `p ∈ [0, 1]` and `N = pN₀ + (1 − p)N₁` as maps. Conclusions: (i) `T` is a degradable extension
of `N`; (ii) `I_c(T, φ) = pI_c(T₀, φ) + (1 − p)I_c(T₁, φ)` for every input state `φ`;
(iii) Eq. (15): some input state `φ` attains `Q^(1)(T) = pI_c(T₀, φ) + (1 − p)I_c(T₁, φ)`;
(iv) Eq. (16): `Q^(1)(T) ≤ pQ^(1)(T₀) + (1 − p)Q^(1)(T₁)`. -/
theorem convexity_of_bounds {a b b' : Type} [Fintype a] [Fintype b] [Fintype b'] [DecidableEq a]
    [DecidableEq b] [DecidableEq b'] (p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (N₀ N₁ N : QChannel a b) (T₀ T₁ : QChannel a b')
    (h₀ : IsDegradableExtension T₀ N₀) (h₁ : IsDegradableExtension T₁ N₁)
    (hN : ∀ X : Matrix a a ℂ, N.apply X = ((p : ℝ) : ℂ) • N₀.apply X + ((1 - p : ℝ) : ℂ) • N₁.apply X) :
    IsDegradableExtension (flagged (ProbVec.two p hp) ![T₀, T₁]) N ∧
      (∀ φ : Matrix a a ℂ, IsDensityOperator φ →
        coherentInfo (flagged (ProbVec.two p hp) ![T₀, T₁]) φ =
          p * coherentInfo T₀ φ + (1 - p) * coherentInfo T₁ φ) ∧
      (∃ φ : Matrix a a ℂ, IsDensityOperator φ ∧
        Q1 (flagged (ProbVec.two p hp) ![T₀, T₁]) =
          p * coherentInfo T₀ φ + (1 - p) * coherentInfo T₁ φ) ∧
      Q1 (flagged (ProbVec.two p hp) ![T₀, T₁]) ≤ p * Q1 T₀ + (1 - p) * Q1 T₁ := by sorry

end SmithSmolinAddExt
