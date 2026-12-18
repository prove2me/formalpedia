-- Prove2me | Theorems.hex_b7.hex_10.Thm_RealQT_proposition_7
-- name    : RealQT.proposition_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:27:24.47262+00:00
-- url     : https://prove2.me/theorems/b710525a-112e-5e7a-a187-773bbc86416c
-- title:
--   Proposition 7 — operationally independent RQT states look like products locally
-- statement:
--   Let $\rho$ be an RQT state of subsystems partitioned into parties (blocks), operationally independent as in Definition 2. Then there are RQT states $\rho_s$ of the parties such that for all real POVMs $\{F^s_a\}_a$ of the parties and all outcomes,
--
--   $$
--   \operatorname{tr}\big[\rho\,(F^1_{a_1}\otimes_K\cdots\otimes_KF^p_{a_p})\big]=\operatorname{tr}\big[(\rho_1\otimes_K\cdots\otimes_K\rho_p)(F^1_{a_1}\otimes_K\cdots\otimes_KF^p_{a_p})\big].
--   $$
--
--   Operationally independent real states are thus locally indistinguishable from product states.
--
--   Differences from the source:
--   - reading: an $n$-partite state and $n$ single-partite states → parties are the blocks of a partition of the subsystems, one state per block; reason: Definition 2's parties may hold several subsystems
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, p. 16 (PDF p. 16), Proposition 7, eq. (16)

import Mathlib
import Definitions.hex_68.hex_98.Def_RealQT_blockKron
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity
import Definitions.hex_55.hex_62.Def_RealQT_IsOpIndep

open scoped Kronecker Matrix ComplexOrder

namespace RealQT

/-- **Proposition 7** (eq. (16), p. 16). Let `ρ` be an RQT state operationally independent w.r.t. a
partition of the subsystems into parties (Definition 2). Then there are RQT states `ρ_s` of the
parties such that `ρ` is locally indistinguishable from `⊗_{K,s} ρ_s`: for all real POVMs `{F^s_a}_a`
of the parties and all outcomes,
`tr[ρ (⊗_{K,s} F^s_{a_s})] = tr[(⊗_{K,s} ρ_s)(⊗_{K,s} F^s_{a_s})]`. -/
theorem proposition_7 (n : ℕ) (κ : Fin n → Type) [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
    (p : ℕ) (b : Fin n → Fin p) (ρ : Matrix (∀ i, κ i) (∀ i, κ i) ℝ)
    (hρ : IsDensity ρ) (hind : IsOpIndep b ρ) :
    ∃ ρs : ∀ s, Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℝ, (∀ s, IsDensity (ρs s)) ∧
      ∀ (α : Fin p → Type) [∀ s, Fintype (α s)]
        (F : ∀ s, α s → Matrix (BlockSpace κ b s) (BlockSpace κ b s) ℝ),
        (∀ s, IsPOVM (F s)) → ∀ a : ∀ s, α s,
          (ρ * blockKron b (fun s => F s (a s))).trace =
            (blockKron b ρs * blockKron b (fun s => F s (a s))).trace := by sorry

end RealQT
