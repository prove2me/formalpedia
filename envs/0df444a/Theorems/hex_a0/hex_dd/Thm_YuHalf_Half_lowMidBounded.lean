-- Prove2me | Theorems.hex_a0.hex_dd.Thm_YuHalf_Half_lowMidBounded
-- name    : YuHalf.Half.lowMidBounded
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-18T01:03:02.4397+00:00
-- url     : https://prove2.me/theorems/a0dd938b-5e59-53d7-9ad2-7c7c4f47d7bf
-- title:
--   Half-order inequality on the whole certified radius |rho| <= R_old
-- statement:
--   Let $R_{old} = \sqrt{1 - ((11139/10000)^2 - 1)^2} \approx 0.97058140$. For every $n \ge 0$, every balanced bounded function $f : \{-1,1\}^n \to [-1,1]$ and every correlation $\rho$ with $|\rho| \le R_{old}$, the half-order deficit $\Delta_\rho(f) = \mathbb{E}[D(T_\rho f)] - D(|\rho|)$, where $D(t) = \sqrt{1 + \sqrt{1-t^2}}$, is non-negative. This is the certified half-order radius, in the YuHalf vocabulary.
-- source:
--   Google Research, symmetric-q-stability-lean v1.0.0 (arXiv:2612.11578): upstream browse/YuHalf/Spec.lean (statement vocabulary) and browse/QStab/Stage2/Assembly.lean (the certified (C) Theorem half at radius R_old).

import Definitions.hex_07.hex_3a.Def_YuHalf_Spec
import Definitions.hex_98.hex_c9.Def_QStab_Spec

theorem YuHalf.Half.lowMidBounded :
    ∀ (N : ℕ) (f : (Fin N → Bool) → ℝ) (ρ : ℝ),
      YuHalf.Spec.IsBalanced f → YuHalf.Spec.IsBounded f → abs ρ ≤ QStab.Spec.R_old →
        0 ≤ YuHalf.Spec.deficit ρ f := by
  sorry
