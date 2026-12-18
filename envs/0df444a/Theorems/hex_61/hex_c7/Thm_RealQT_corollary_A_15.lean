-- Prove2me | Theorems.hex_61.hex_c7.Thm_RealQT_corollary_A_15
-- name    : RealQT.corollary_A_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:56.542881+00:00
-- url     : https://prove2.me/theorems/61c7dbce-3a3f-59b9-8491-2085f77c28f2
-- title:
--   Corollary A.15 — R-product states of QT images are operationally independent
-- statement:
--   Let $n\ge1$ subsystems be partitioned into $p$ blocks, let $\sigma_s$ be QT states of the blocks and $\rho_s=\tfrac12\bar\Gamma\{\sigma_s\}$ their real images (party-wise layout). Then $\rho=2^{p-1}\rho_1\otimes_R\cdots\otimes_R\rho_p$ is an RQT state,
--
--   $$
--   \operatorname{tr}\big[\rho\,(L_1\otimes_K\cdots\otimes_KL_p)\big]=\prod_{s=1}^p\operatorname{tr}[\rho_sL_s]
--   $$
--
--   for all real symmetric $L_s$ on the blocks, and $\rho$ is operationally independent with respect to the blocks (Definition 2, real POVMs).
--
--   This is how independent sources are represented in the real model even though $\rho$ is not a Kronecker product.
--
--   Differences from the source:
--   - reading: an $n$-partite RQT state in R-product form → $2^{p-1}\rho_1\otimes_R\cdots\otimes_R\rho_p$ with $\rho_s=\tfrac12\bar\Gamma\{\sigma_s\}$ images of QT states; reason: the proof relies on Lemma A.14 items 3–4, which need images (see its correction); with arbitrary real factors the factorisation fails
--   - generalization: operational independence (POVM elements) → also the trace factorisation for all real symmetric $L_s$; reason: POVM elements are real symmetric
--   - encoding: partitions of the parties into sources / measurement groups → labellings $b:\{1..n\}\to\{1..p\}$ onto (nonempty blocks), operators on blocks indexed by the subsystems of the block; reason: the factor order (the source's $\cong$ and permutations $\Pi$) is explicit in the indexing
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, p. 36 (PDF p. 36), Corollary A.15

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_f1.hex_83.Def_RealQT_nGamma
import Definitions.hex_68.hex_98.Def_RealQT_blockKron
import Definitions.hex_3c.hex_ed.Def_RealQT_rprodBlocks
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity
import Definitions.hex_55.hex_62.Def_RealQT_IsOpIndep

open scoped Kronecker Matrix ComplexOrder

namespace RealQT

/-- **Corollary A.15** (p. 36). An `n`-partite RQT state in R-product form is operationally
independent. For `n ≥ 1` subsystems partitioned into `p` blocks, QT states `σ_s` of the blocks and
`ρ_s = ½Γ̄{σ_s}` (party-wise layout), the state `ρ = 2^{p−1} ρ₁ ⊗_R ⋯ ⊗_R ρ_p` is an RQT state,
`tr[ρ (L₁ ⊗_K ⋯ ⊗_K L_p)] = ∏_s tr[ρ_s L_s]` for all real symmetric `L_s` on the blocks, and `ρ` is
operationally independent w.r.t. the block partition (Definition 2, real POVMs). -/
theorem corollary_A_15 (n : ℕ) (hn : 1 ≤ n) (κ : Fin n → Type) [∀ i, Fintype (κ i)]
    [∀ i, DecidableEq (κ i)] (p : ℕ) (b : Fin n → Fin p) (hb : Function.Surjective b)
    (σ : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℂ) (hσ : ∀ s, IsDensity (σ s)) :
    IsDensity ((2 : ℝ) ^ (p - 1) • rprodBlocks b (fun s => (1 / 2 : ℝ) • nGammaPW (σ s))) ∧
    (∀ L : ∀ s, Matrix (BlockSpace (fun i => Fin 2 × κ i) b s)
        (BlockSpace (fun i => Fin 2 × κ i) b s) ℝ, (∀ s, (L s)ᵀ = L s) →
      ((2 : ℝ) ^ (p - 1) • rprodBlocks b (fun s => (1 / 2 : ℝ) • nGammaPW (σ s)) *
          blockKron b L).trace =
        ∏ s, ((1 / 2 : ℝ) • nGammaPW (σ s) * L s).trace) ∧
    IsOpIndep b ((2 : ℝ) ^ (p - 1) • rprodBlocks b (fun s => (1 / 2 : ℝ) • nGammaPW (σ s))) := by sorry

end RealQT
