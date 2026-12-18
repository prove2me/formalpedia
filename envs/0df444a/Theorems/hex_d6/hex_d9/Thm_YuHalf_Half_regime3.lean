-- Prove2me | Theorems.hex_d6.hex_d9.Thm_YuHalf_Half_regime3
-- name    : YuHalf.Half.regime3
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-18T00:51:52.183997+00:00
-- url     : https://prove2.me/theorems/d6d9f6ae-3a5f-553c-8029-5b02af33cd0e
-- title:
--   Half-order inequality on the certified mid band 13/25 <= |rho| <= R_old
-- statement:
--   Let $R_{old} = \sqrt{1 - ((11139/10000)^2 - 1)^2} \approx 0.97058140$. For every $n \ge 0$, every balanced bounded function $f : \{-1,1\}^n \to [-1,1]$ and every correlation $\rho$ with $13/25 \le |\rho| \le R_{old}$, the half-order deficit $\Delta_\rho(f) = \mathbb{E}[D(T_\rho f)] - D(|\rho|)$, where $D(t) = \sqrt{1 + \sqrt{1-t^2}}$, is non-negative. This is the mid band of Yu's $q=1/2$ symmetric noise-stability conjecture, stated in the YuHalf vocabulary.
-- source:
--   Google Research, symmetric-q-stability-lean v1.0.0 (arXiv:2612.11578): upstream browse/YuHalf/Spec.lean (statement vocabulary) and browse/QStab/Stage2/Assembly.lean (the certified (C) Theorem half at radius R_old).

import Definitions.hex_07.hex_3a.Def_YuHalf_Spec
import Definitions.hex_98.hex_c9.Def_QStab_Spec

theorem YuHalf.Half.regime3 :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      YuHalf.Spec.IsBalanced f → YuHalf.Spec.IsBounded f → 13 / 25 ≤ abs ρ → abs ρ ≤ QStab.Spec.R_old →
        0 ≤ YuHalf.Spec.deficit ρ f := by
  sorry
