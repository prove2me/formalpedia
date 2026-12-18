-- Prove2me | Theorems.hex_a2.hex_47.Thm_RealQT_corollary_A_13
-- name    : RealQT.corollary_A_13
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:48.307318+00:00
-- url     : https://prove2.me/theorems/a24785d7-4b8e-5dd4-8c21-65d74942b565
-- title:
--   Corollary A.13 — the multi-source multilocal image is an RNQT model
-- statement:
--   Let $n\ge1$ subsystems have complex spaces $\mathbb C^{d_i}$, partitioned into $p$ sources $S_1,\dots,S_p$ and into $m$ measurement groups $M_1,\dots,M_m$ (real side in the party-wise layout). The image of the multi-source multilocal QT model under $(\tfrac12\bar\Gamma^{(n)},\bar\Gamma^{(n)})$ is a sub-model of an $n$-partite multilocal RQT model with the state composition replaced by $\otimes_{\mathrm R}=2(\cdot\otimes_R\cdot)$ and the effect composition by $\otimes_{R^*}=\otimes_R$:
--
--   1. for QT states $\rho_s$ of the sources, each $\tfrac12\bar\Gamma\{\rho_s\}$ is an RQT state and
--   $$\tfrac12\bar\Gamma^{(n)}\{\rho_1\otimes_K\cdots\otimes_K\rho_p\}=2^{p-1}\,\tfrac12\bar\Gamma\{\rho_1\}\otimes_R\cdots\otimes_R\tfrac12\bar\Gamma\{\rho_p\};$$
--   2. for complex $F_t$ on the measurement groups, $\bar\Gamma^{(n)}\{F_1\otimes_K\cdots\otimes_KF_m\}=\bar\Gamma\{F_1\}\otimes_R\cdots\otimes_R\bar\Gamma\{F_m\}$, each $\bar\Gamma\{F_t\}$ being real symmetric positive semidefinite when $F_t$ is an effect;
--   3. $\operatorname{Re}\operatorname{tr}[\rho(F_1\otimes_K\cdots\otimes_KF_m)]=\operatorname{tr}[\tfrac12\bar\Gamma^{(n)}\{\rho\}\,\bar\Gamma^{(n)}\{F_1\otimes_K\cdots\otimes_KF_m\}]$ for every QT state $\rho$ and Hermitian $F_t$.
--
--   Here $\bar\Gamma\{\cdot\}$ on a group of $k$ subsystems is $\bar\Gamma^{(k)}$.
--
--   Differences from the source:
--   - reading: 'form a sub-model … with the state and effect composition rules replaced' → the conjunction of (1)–(3); reason: the source's notion of sub-model made explicit
--   - encoding: partitions of the parties into sources / measurement groups → labellings $b:\{1..n\}\to\{1..p\}$ onto (nonempty blocks), operators on blocks indexed by the subsystems of the block; reason: the factor order (the source's $\cong$ and permutations $\Pi$) is explicit in the indexing
--   - encoding: iterated R-products $\otimes_R\cdots\otimes_R$ → one conjugation by $\bar I^{(n)}\otimes\mathbb 1$ of the blockwise Kronecker product; reason: equals the iterated R-product by Lemma B.7
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, p. 33 (PDF p. 33), Corollary A.13

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_f1.hex_83.Def_RealQT_nGamma
import Definitions.hex_68.hex_98.Def_RealQT_blockKron
import Definitions.hex_3c.hex_ed.Def_RealQT_rprodBlocks
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity

open scoped Kronecker Matrix ComplexOrder

namespace RealQT

/-- **Corollary A.13** (p. 33). The image of the `n`-partite multiple-source multilocal QT model under
`(½Γ̄⁽ⁿ⁾, Γ̄⁽ⁿ⁾)` is a sub-model of an `n`-partite multilocal RQT model with the state composition
replaced by `⊗_{R,upright} = 2(· ⊗_R ·)` and the effect composition by `⊗_{R*} = ⊗_R`. For `n ≥ 1`
subsystems, a source partition `S` into `p` blocks and a measurement partition `M` into `m` blocks
(party-wise layout):
(a) for QT states `ρ_s` of the source blocks, each `½Γ̄{ρ_s}` is an RQT state and
`½Γ̄⁽ⁿ⁾{⊗_{K,s} ρ_s} = 2^{p−1} ⊗_{R,s} ½Γ̄{ρ_s}`;
(b) for complex `F_t` on the measurement blocks, `Γ̄⁽ⁿ⁾{⊗_{K,t} F_t} = ⊗_{R,t} Γ̄{F_t}`, and each `Γ̄{F_t}`
is real symmetric positive semidefinite when `F_t` is an effect;
(c) `Re tr[ρ (⊗_{K,t} F_t)] = tr[½Γ̄⁽ⁿ⁾{ρ} Γ̄⁽ⁿ⁾{⊗_{K,t} F_t}]` for every QT state `ρ` and Hermitian `F_t`. -/
theorem corollary_A_13 (n : ℕ) (hn : 1 ≤ n) (κ : Fin n → Type) [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (p m : ℕ) (bS : Fin n → Fin p) (hbS : Function.Surjective bS)
    (bM : Fin n → Fin m) (hbM : Function.Surjective bM) :
    (∀ ρs : ∀ s, Matrix (BlockSpace κ bS s) (BlockSpace κ bS s) ℂ, (∀ s, IsDensity (ρs s)) →
      (∀ s, IsDensity ((1 / 2 : ℝ) • nGammaPW (ρs s))) ∧
      (1 / 2 : ℝ) • nGammaPW (blockKron bS ρs) =
        (2 : ℝ) ^ (p - 1) • rprodBlocks bS (fun s => (1 / 2 : ℝ) • nGammaPW (ρs s))) ∧
    (∀ F : ∀ t, Matrix (BlockSpace κ bM t) (BlockSpace κ bM t) ℂ,
      nGammaPW (blockKron bM F) = rprodBlocks bM (fun t => nGammaPW (F t)) ∧
      ((∀ t, IsEffect (F t)) → ∀ t, (nGammaPW (F t)).PosSemidef)) ∧
    (∀ (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℂ) (F : ∀ t, Matrix (BlockSpace κ bM t) (BlockSpace κ bM t) ℂ),
      IsDensity ρ → (∀ t, (F t).IsHermitian) →
      (ρ * blockKron bM F).trace.re =
        ((1 / 2 : ℝ) • nGammaPW ρ * nGammaPW (blockKron bM F)).trace) := by sorry

end RealQT
