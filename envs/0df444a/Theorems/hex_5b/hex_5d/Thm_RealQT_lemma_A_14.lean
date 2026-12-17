-- Prove2me | Theorems.hex_5b.hex_5d.Thm_RealQT_lemma_A_14
-- name    : RealQT.lemma_A_14
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:59.295234+00:00
-- url     : https://prove2.me/theorems/5b5d4c12-c619-5f2a-81c5-29347e6730d8
-- title:
--   Lemma A.14 — traces of R-products against Kronecker products (corrected: image hypothesis in items 3–4)
-- statement:
--   Let $j,k\ge1$, let $A,L$ be real $j$-fold matrices and $B,R$ real $k$-fold matrices (Kronecker products read in the phase-left layout). Then
--
--   $$
--   \operatorname{tr}[(A\otimes_RB)(L\otimes_KR)]=\operatorname{tr}[(A\otimes_RB)(L\otimes_RR)].
--   $$
--
--   If $A$ is $j$-fold special symmetric and $B$ is $k$-fold special symmetric (symmetric and commuting with $\bar J^{(j)}_{d_A}$, resp. $\bar J^{(k)}_{d_B}$; Definition A.6), then for all $L,R$
--
--   $$
--   \operatorname{tr}[(A\otimes_RB)(L\otimes_KR)]=\operatorname{tr}[(AL)\otimes_R(BR)].
--   $$
--
--   If $A=\bar\Gamma^{(j)}\{A_0\}$ and $B=\bar\Gamma^{(k)}\{B_0\}$ with $A_0,B_0$ Hermitian, and $L=L^T$, $R=R^T$, then
--
--   $$
--   \operatorname{tr}[(A\otimes_RB)(L\otimes_KR)]=\tfrac12\operatorname{tr}[AL]\operatorname{tr}[BR]=\tfrac12\operatorname{tr}[(A\otimes_KB)(L\otimes_KR)].
--   $$
--
--   Measured with Kronecker-product effects, R-product states of QT images factorise.
--
--   Differences from the source:
--   - reading: $A\in SY_{d_A}(\mathbb R)$, $B\in SY_{d_B}(\mathbb R)$ for $j$- and $k$-fold matrices in item 2 → $A$, $B$ symmetric and commuting with $\bar J^{(j)}_{d_A}$, resp. $\bar J^{(k)}_{d_B}$; reason: the $n$-fold special symmetric class of Definition A.6, which is $SY$ (Definition A.4) at $j=k=1$; (44) holds on this whole class since such $A,B$ commute with $\bar I=-\bar J^2$ and hence with $\bar I^{(j+k)}$
--   - correction: items 3–4 for $A\in SY_{d_A}(\mathbb R)$, $B\in SY_{d_B}(\mathbb R)$ → $A=\bar\Gamma^{(j)}\{A_0\}$, $B=\bar\Gamma^{(k)}\{B_0\}$ with $A_0,B_0$ Hermitian; reason: for a $j$-fold $A$ that is only symmetric and $\bar J^{(j)}$-commuting, (45)–(46) fail ($A=\mathbb 1$, $j=2$, $k=1$, $d_A=1$, $B=\bar\Gamma\{b\}$, $L=R=\mathbb 1$: $2\operatorname{Re}b$ vs $4\operatorname{Re}b$); the proof's expansion (49)–(50) uses $\bar I^{(j)}_dA=A$, which holds for images (Lemma A.8); for $j=k=1$ the images of Hermitian matrices are exactly $SY$ (Proposition A.3)
--   - encoding: $\cong$ (phase factors moved to the left) → equality in the phase-left layout, rows indexed by $\{0,1\}^n\times\iota$; reason: the source's identification made explicit
--   - encoding: the $n$-fold matrices for $n\in\mathbb N$ → hypothesis $1\le n$; reason: Definition B.2 defines $\bar I^{(n)},\bar J^{(n)}$ only from $n=1$; Lean's placeholder at $n=0$ is excluded
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, p. 35 (PDF p. 35), Lemma A.14, eqs. (43)–(46), pp. 35–36

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_f1.hex_83.Def_RealQT_nGamma
import Definitions.hex_60.hex_39.Def_RealQT_rprod

open scoped Kronecker Matrix ComplexOrder

namespace RealQT

/-- **Lemma A.14** (traces of R-products against Kronecker products, eqs. (43)–(46), pp. 35–36;
items 3–4 for images of Hermitian matrices). For `j, k ≥ 1`, real `A, L` (`j`-fold) and `B, R`
(`k`-fold), Kronecker products in the phase-left layout:
(43) `tr[(A ⊗_R B)(L ⊗_K R)] = tr[(A ⊗_R B)(L ⊗_R R)]` for all `A, B, L, R`;
(44) `tr[(A ⊗_R B)(L ⊗_K R)] = tr[(AL) ⊗_R (BR)]` for every `j`-fold special symmetric `A` and
`k`-fold special symmetric `B` (Definition A.6: symmetric and commuting with `J̄⁽ʲ⁾_{d_A}`,
resp. `J̄⁽ᵏ⁾_{d_B}`) and all `L, R`;
and if `A = Γ̄⁽ʲ⁾{A₀}`, `B = Γ̄⁽ᵏ⁾{B₀}` with `A₀, B₀` Hermitian and `L, R` symmetric:
(45) `tr[(A ⊗_R B)(L ⊗_K R)] = ½ tr[AL] tr[BR]`, (46) `= ½ tr[(A ⊗_K B)(L ⊗_K R)]`. -/
theorem lemma_A_14 (j k : ℕ) (hj : 1 ≤ j) (hk : 1 ≤ k)
    {ιA ιB : Type*} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] :
    (∀ (A L : Matrix ((Fin j → Fin 2) × ιA) ((Fin j → Fin 2) × ιA) ℝ)
        (B R : Matrix ((Fin k → Fin 2) × ιB) ((Fin k → Fin 2) × ιB) ℝ),
      (rprod A B * kronPL L R).trace = (rprod A B * rprod L R).trace) ∧
    (∀ (A L : Matrix ((Fin j → Fin 2) × ιA) ((Fin j → Fin 2) × ιA) ℝ)
        (B R : Matrix ((Fin k → Fin 2) × ιB) ((Fin k → Fin 2) × ιB) ℝ),
      Aᵀ = A → (Jbar j ⊗ₖ (1 : Matrix ιA ιA ℝ)) * A = A * (Jbar j ⊗ₖ (1 : Matrix ιA ιA ℝ)) →
      Bᵀ = B → (Jbar k ⊗ₖ (1 : Matrix ιB ιB ℝ)) * B = B * (Jbar k ⊗ₖ (1 : Matrix ιB ιB ℝ)) →
        (rprod A B * kronPL L R).trace = (rprod (A * L) (B * R)).trace) ∧
    ∀ (A₀ : Matrix ιA ιA ℂ) (B₀ : Matrix ιB ιB ℂ), A₀.IsHermitian → B₀.IsHermitian →
      ∀ (L : Matrix ((Fin j → Fin 2) × ιA) ((Fin j → Fin 2) × ιA) ℝ)
        (R : Matrix ((Fin k → Fin 2) × ιB) ((Fin k → Fin 2) × ιB) ℝ),
        Lᵀ = L → Rᵀ = R →
          (rprod (nGamma j A₀) (nGamma k B₀) * kronPL L R).trace =
              (1 / 2 : ℝ) * (nGamma j A₀ * L).trace * (nGamma k B₀ * R).trace ∧
          (rprod (nGamma j A₀) (nGamma k B₀) * kronPL L R).trace =
              (1 / 2 : ℝ) * (kronPL (nGamma j A₀) (nGamma k B₀) * kronPL L R).trace := by sorry

end RealQT
