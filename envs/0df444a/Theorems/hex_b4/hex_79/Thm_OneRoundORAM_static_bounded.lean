-- Prove2me | Theorems.hex_b4.hex_79.Thm_OneRoundORAM_static_bounded
-- name    : OneRoundORAM.static_bounded
-- status  : Proved
-- author  : @axhoover
-- created : 2026-11-29T18:26:06.752134+00:00
-- url     : https://prove2.me/theorems/b479f3b0-f5bf-52c7-8d34-70e70b8fd38f
-- title:
--   Static ORAM on bounded sequences: $2p + r \ge T$
-- statement:
--   Take a $k$-round balls-in-bins ORAM scheme that is static (reads never change physical memory), has $r$ registers, worst-case overhead $p$, and $|B_1| \ge N_1$. Let $T$ be a natural number with $T \le \sqrt{N_1}$. Suppose every list of $N_1 + T + 1$ operations has correctness advantage $0$, and every obliviousness adversary issuing $N_1 + T + 1$ queries has advantage $0$. Then $$T \;\le\; 2p + r.$$

import Mathlib
import Definitions.hex_80.hex_59.Def_OneRoundORAM

namespace OneRoundORAM

theorem static_bounded {B₁ R : Type} [Fintype B₁] [Fintype R] [Nonempty R]
    (k N₁ N₂ m r w₂ p T : ℕ)
    (O : Scheme k B₁ (BBlock B₁ w₂) (BState m r B₁) R N₁ N₂)
    (hbb : O.IsBallsInBins) (hst : O.IsStatic) (hB : N₁ ≤ Fintype.card B₁)
    (hp : O.WorstCaseOverhead p) (hT : (T : ℝ) ≤ Real.sqrt N₁)
    (hcor : ∀ ops : List (Op N₁ B₁), ops.length = N₁ + T + 1 → O.corAdv ops = 0)
    (hobl : ∀ A : OblAdversary N₁ N₂ B₁, A.queries.length = N₁ + T + 1 → O.oblAdv A = 0) :
    T ≤ 2 * p + r := by sorry

end OneRoundORAM
