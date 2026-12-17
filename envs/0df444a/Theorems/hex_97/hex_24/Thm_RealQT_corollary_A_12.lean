-- Prove2me | Theorems.hex_97.hex_24.Thm_RealQT_corollary_A_12
-- name    : RealQT.corollary_A_12
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:46.566764+00:00
-- url     : https://prove2.me/theorems/9724d4ad-2b2b-5ff8-9eb0-884d5895effc
-- title:
--   Corollary A.12 — the single-source local image is an RQT model with effects composed by $\otimes_R$
-- statement:
--   Let $n\ge1$ parties have complex spaces $\mathbb C^{d_i}$, written party-wise as $\bigotimes_i\mathbb R^{2d_i}$ on the real side. The image of the $n$-partite single-source local QT model under $(\tfrac12\bar\Gamma^{(n)},\bar\Gamma)$ is a sub-model of the RQT model of dimension $\prod_i2d_i$ in which the effect composition $\otimes_K$ is replaced by $\otimes_{R^*}=\otimes_R$:
--
--   1. $\tfrac12\bar\Gamma^{(n)}\{\rho\}$ is an RQT state for every QT state $\rho$;
--   2. $\{\bar\Gamma\{A_a\}\}_a$ is an RQT POVM on $\mathbb R^{2d_i}$ for every QT POVM $\{A_a\}_a$ of party $i$;
--   3. $\bar\Gamma\{A_1\}\otimes_R\cdots\otimes_R\bar\Gamma\{A_n\}=\bar\Gamma^{(n)}\{A_1\otimes_K\cdots\otimes_KA_n\}$ for all local complex $A_i$;
--   4. $\operatorname{Re}\operatorname{tr}[\rho(A_1\otimes_K\cdots\otimes_KA_n)]=\operatorname{tr}\big[\tfrac12\bar\Gamma^{(n)}\{\rho\}\,(\bar\Gamma\{A_1\}\otimes_R\cdots\otimes_R\bar\Gamma\{A_n\})\big]$ for every QT state $\rho$ and Hermitian $A_i$.
--
--   Differences from the source:
--   - reading: 'is a sub-model of the single-partite RQT model … with the effect composition rule replaced by $\otimes_{R^*}$' → the conjunction of (1)–(4); reason: the source's notion of sub-model made explicit
--   - encoding: $\otimes_R$ of $n$ single-party matrices, with $\cong$ → one conjugation by $\bar I^{(n)}\otimes\mathbb 1$ of their Kronecker product, in the party-wise layout; reason: equals the iterated R-product by Lemma B.7
--   - generalization: (3) and (4) for the model's effects → (3) for all complex $A_i$, (4) for all Hermitian $A_i$; reason: effects are Hermitian
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, p. 31 (PDF p. 31), Corollary A.12

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_12.hex_b8.Def_RealQT_stdMap
import Definitions.hex_f1.hex_83.Def_RealQT_nGamma
import Definitions.hex_68.hex_98.Def_RealQT_blockKron
import Definitions.hex_3c.hex_ed.Def_RealQT_rprodBlocks
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity

open scoped Kronecker Matrix ComplexOrder

namespace RealQT

/-- **Corollary A.12** (p. 31). The image of the `n`-partite single-source local QT model under
`(½Γ̄⁽ⁿ⁾, Γ̄⁽ⁿ⁾)` is a sub-model of the single-partite RQT model with the effect composition `⊗_K`
replaced by `⊗_{R*} = ⊗_R`: for `n ≥ 1` (party-wise layout `⊗ᵢ ℝ^{2dᵢ}`)
(a) `½Γ̄⁽ⁿ⁾{ρ}` is an RQT state for every QT state `ρ`;
(b) `{Γ̄{A_a}}_a` is an RQT POVM on `ℝ^{2dᵢ}` for every QT POVM `{A_a}_a` of party `i`;
(c) `Γ̄{A₁} ⊗_R ⋯ ⊗_R Γ̄{Aₙ} = Γ̄⁽ⁿ⁾{A₁ ⊗_K ⋯ ⊗_K Aₙ}` for all local complex `Aᵢ`;
(d) `Re tr[ρ (A₁ ⊗_K ⋯ ⊗_K Aₙ)] = tr[½Γ̄⁽ⁿ⁾{ρ} (Γ̄{A₁} ⊗_R ⋯ ⊗_R Γ̄{Aₙ})]` for every QT state `ρ` and
Hermitian `Aᵢ`. -/
theorem corollary_A_12 (n : ℕ) (hn : 1 ≤ n) (κ : Fin n → Type) [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] :
    (∀ ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ, IsDensity ρ → IsDensity ((1 / 2 : ℝ) • nGammaPW ρ)) ∧
    (∀ i (α : Type) [Fintype α] (F : α → Matrix (κ i) (κ i) ℂ),
      IsPOVM F → IsPOVM (fun a => stdMap (F a))) ∧
    (∀ A : ∀ i, Matrix (κ i) (κ i) ℂ, rprodPi (fun i => stdMap (A i)) = nGammaPW (piKron A)) ∧
    (∀ (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) (A : ∀ i, Matrix (κ i) (κ i) ℂ),
      IsDensity ρ → (∀ i, (A i).IsHermitian) →
      (ρ * piKron A).trace.re =
        ((1 / 2 : ℝ) • nGammaPW ρ * rprodPi (fun i => stdMap (A i))).trace) := by sorry

end RealQT
